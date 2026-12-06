import Layered.Check.CheckBlock

/-!
# Restoring the Nested Recursors (`inductive.rs:2330-2843`)

`Nested::restore_recursors` rewrites the recursors generated for the auxiliary block back to the nested
types: each auxiliary type applied to the parameters becomes its container application, each auxiliary
constructor the container's constructor, and each auxiliary recursor name the restored one. Every step
writes only the term scope (`Nested::bind` also runs a fresh checker, whose checking store it keeps), so
the terms grow and keep their invariants. A term that mentions only the nested pass's parameters restores
to a term that mentions only them, so binding the parameters back over a restored type or rule closes it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Growing only the term scope -/

/-- `t'` replaces only the term scope of `t`, extends its nodes and keeps the store invariant. -/
def ScopeGrow (t t' : term.Terms) : Prop :=
  StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ ScopeOnly t t'

theorem ScopeGrow.refl {t : term.Terms} (hok : StoreOK t.u.levels t.scope) : ScopeGrow t t :=
  ⟨hok, ArenaExtends.refl _, ScopeOnly.refl _⟩

theorem ScopeGrow.trans {a b c : term.Terms} (h1 : ScopeGrow a b) (h2 : ScopeGrow b c) : ScopeGrow a c :=
  ⟨h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem ScopeGrow.termsGrow {t t' : term.Terms} (h : ScopeGrow t t') : TermsGrow t t' := by
  intro _ hlw hinst
  obtain ⟨hok', hx, hs⟩ := h
  have hu : t'.u = t.u := by rw [hs]
  refine ⟨hok', hu ▸ hlw, hinst.scope_grow hs hx, hx, by rw [hu]; exact ArenaExtends.refl _⟩

/-- `inp'` replaces only the terms and the checking store of `inp`, and the terms grow in scope only. -/
def RestoreStep (inp inp' : parse.Input) : Prop :=
  ∃ t c, inp' = { inp with t := t, checks := c } ∧ ScopeGrow inp.t t

theorem RestoreStep.refl {inp : parse.Input} (hok : StoreOK inp.t.u.levels inp.t.scope) : RestoreStep inp inp :=
  ⟨inp.t, inp.checks, rfl, ScopeGrow.refl hok⟩

theorem RestoreStep.trans {a b c : parse.Input} (h1 : RestoreStep a b) (h2 : RestoreStep b c) : RestoreStep a c := by
  obtain ⟨t1, c1, rfl, g1⟩ := h1
  obtain ⟨t2, c2, rfl, g2⟩ := h2
  exact ⟨t2, c2, rfl, g1.trans g2⟩

theorem RestoreStep.terms {inp : parse.Input} {t : term.Terms} (h : ScopeGrow inp.t t) :
    RestoreStep inp { inp with t := t } :=
  ⟨t, inp.checks, rfl, h⟩

theorem RestoreStep.grow {inp inp' : parse.Input} (h : RestoreStep inp inp') : ScopeGrow inp.t inp'.t := by
  obtain ⟨t, c, rfl, g⟩ := h
  exact g

/-! ### The nested pass's parameters -/

/-- The allowed locals of a restored term: the nested pass's parameters. -/
def paramsF (pqs : List (U32 × RawTerm)) : Nat → Prop := addQs (fun _ => False) pqs

/-- The nested pass's parameters `pqs` over the nodes `nodes`: they are opened locals of its saved locals,
each parameter's type mentions only earlier parameters, and each container application it rewrites to
mentions only parameters. -/
def NestedRestoreAt (nodes : verified_arena.Arena expr_ast.Node) (nst : inductive.Nested)
    (pqs : List (U32 × RawTerm)) : Prop :=
  nst.params.val.length < 2 ^ 32 ∧ OpenedRun nodes nst.locals nst.params.val pqs ∧
    TeleScoped (fun _ => False) pqs ∧ ∀ p ∈ nst.mapping.val, RawScoped nodes p.2 (paramsF pqs)

theorem NestedRestoreAt.mono {a b : verified_arena.Arena expr_ast.Node} {nst : inductive.Nested}
    {pqs : List (U32 × RawTerm)} (h : NestedRestoreAt a nst pqs) (hx : ArenaExtends a b) :
    NestedRestoreAt b nst pqs :=
  ⟨h.1, h.2.1.grow hx ⟨[], by simp⟩, h.2.2.1, fun p hp => (h.2.2.2 p hp).mono hx fun _ h => h⟩

/-! ### Helpers -/

theorem slice_find_mem {T P : Type} {inst : core.ops.function.FnMut P T Bool} {p : P} :
    ∀ {it it' : core.slice.iter.Iter T} {x : T},
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find inst it p = ok (some x, it') →
      x ∈ sliceRest it := by
  intro it it' x h
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find at h
  revert h
  suffices ∀ (it it' : core.slice.iter.Iter T) (p : P) (o : Option T),
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter T) inst it p = ok (o, it') →
      ∀ x, o = some x → x ∈ sliceRest it from fun h => this _ _ _ _ h x rfl
  intro it it' p o h
  revert h
  revert it it' p o
  partial_induct StdModel.find
  intro loop ih it it' p o h x hx
  dsimp only at h
  obtain ⟨⟨item, it1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases item with
  | none => cases Result.ok_injective h; cases hx
  | some y =>
    obtain ⟨⟨keep, p1⟩, -, h⟩ := bind_eq_ok h
    have hy : y ∈ sliceRest it := List.mem_of_mem_head? ho.symm
    cases keep
    · have := ih _ _ _ _ h x hx
      rw [hrest] at this
      exact List.mem_of_mem_tail this
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hx
      exact hy

theorem forall₂_choose {α β : Type} {R : α → β → Prop} {Q : β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, R x y ∧ Q y) → ∃ ys, List.Forall₂ R l ys ∧ ∀ y ∈ ys, Q y
  | [], _ => ⟨[], .nil, by simp⟩
  | x :: xs, h => by
    obtain ⟨y, hy, hq⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, hqs⟩ := forall₂_choose (l := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, .cons hy hys, by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hq
      · exact hqs z hz⟩

theorem slice_index_from_mem {s sl : Slice U32} {a : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s { start := a } = ok sl) :
    ∀ x ∈ sl.val, x ∈ s.val := by
  unfold core.slice.index.Slice.index at h
  dsimp only [core.slice.index.SliceIndexRangeFromUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    intro x hx
    simp [Slice.drop, Slice.from_val] at hx
    exact List.mem_of_mem_drop hx
  · simp at h

theorem slice_index_to_mem {s sl : Slice U32} {a : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) s { «end» := a } = ok sl) :
    ∀ x ∈ sl.val, x ∈ s.val := by
  unfold core.slice.index.Slice.index at h
  dsimp only [core.slice.index.SliceIndexRangeToUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    intro x hx
    have hx' : x ∈ s.val.slice 0 a.val := by simpa [Slice.from_val] using hx
    simp only [List.slice, List.drop_zero] at hx'
    exact List.mem_of_mem_take hx'
  · simp at h

theorem checker_new_terms {t : term.Terms} {ev : env.Environment} {s : nbe.Store} {ps : alloc.vec.Vec U32}
    {ck : check.Checker} (h : check.Checker.new t ev synthetic.Context.LIVE s ps = ok ck) : ck.en.t = t := by
  unfold check.Checker.new check.Checker.with_safety at h
  obtain ⟨s1, _, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (engine_new_fields hen).1

/-! ### `Nested::bind` -/

/-- `Nested::bind` (`inductive.rs:2392-2405`) binds the nested pass's parameters over a term that
mentions only them, on a fresh checker over its saved locals: the result is closed. -/
theorem nested_bind_ok {nst : inductive.Nested} {inp inp' : parse.Input} {e r : U32} {lambda : Bool}
    {pqs : List (U32 × RawTerm)} (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hn : NestedRestoreAt inp.t.scope.nodes nst pqs) (he : RawScoped inp.t.scope.nodes e (paramsF pqs))
    (h : inductive.Nested.bind nst inp e lambda = ok (r, inp')) :
    RestoreStep inp inp' ∧ RawScoped inp'.t.scope.nodes r (fun _ => False) := by
  unfold inductive.Nested.bind at h
  obtain ⟨⟨t, d⟩, ht, h⟩ := bind_eq_ok h
  cases take_terms ht
  obtain ⟨⟨s, d1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨v, -, h⟩ := bind_eq_ok h
  obtain ⟨ck, hck, h⟩ := bind_eq_ok h
  have hckt := checker_new_terms hck
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  rw [vec_clone_ok (fun _ => rfl)] at hv1
  cases Result.ok_injective hv1
  obtain ⟨e1, he1, h⟩ := bind_eq_ok h
  unfold nbe.Engine.initialize_locals at he1
  obtain ⟨b, -, he1⟩ := bind_eq_ok he1
  obtain ⟨_, -, he1⟩ := bind_eq_ok he1
  cases Result.ok_injective he1
  obtain ⟨v2, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨e2, ck1⟩, hb, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, s2⟩, hip, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold check.Checker.into_parts nbe.Engine.into_parts at hip
  cases Result.ok_injective hip
  obtain ⟨rb, hrb, hfb⟩ := he
  obtain ⟨t', hck1, hok', hx, -, hr⟩ := checker_bind_ok (by simpa [hckt] using hok)
    (by simpa [hckt, alloc.vec.Vec.deref] using hn.2.1.1) (by simpa [alloc.vec.Vec.deref] using hn.1)
    (by simpa [hckt] using hrb) hb
  have hs := checker_bind_scopeOnly hb
  subst hck1
  simp only [hckt] at hx hs hr
  refine ⟨⟨t', ck.en.s, rfl, hok', hx, hs⟩, ⟨_, hr, fun i hi => ?_⟩⟩
  exact bindRaw_scoped hn.2.2.1 (fun j hj => hfb j hj) i hi

/-! ### The `restore` block -/

/-- `restore_all`'s loop: the elements still to restore and those restored mention only parameters. -/
def RestoreAllLoopSpec
    (fn : core.slice.iter.Iter U32 → inductive.Nested → parse.Input → alloc.vec.Vec U32 →
      Result ((core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × parse.Input)) :
    Prop :=
  ∀ {iter : core.slice.iter.Iter U32} {nst : inductive.Nested} {inp : parse.Input} {out : alloc.vec.Vec U32}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)} {inp' : parse.Input}
    {pqs : List (U32 × RawTerm)},
    fn iter nst inp out = ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAt inp.t.scope.nodes nst pqs →
    (∀ x ∈ sliceRest iter, RawScoped inp.t.scope.nodes x (paramsF pqs)) →
    (∀ x ∈ out.val, RawScoped inp.t.scope.nodes x (paramsF pqs)) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → ∀ x ∈ v.val, RawScoped inp'.t.scope.nodes x (paramsF pqs)

/-- `restore`: a term that mentions only parameters restores to one. -/
def RestoreSpec
    (fn : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)) : Prop :=
  ∀ {nst : inductive.Nested} {inp : parse.Input} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {inp' : parse.Input} {pqs : List (U32 × RawTerm)},
    fn nst inp e = ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAt inp.t.scope.nodes nst pqs →
    RawScoped inp.t.scope.nodes e (paramsF pqs) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope.nodes v (paramsF pqs)

/-- `restore_all`. -/
def RestoreAllSpec
    (fn : inductive.Nested → parse.Input → Slice U32 →
      Result ((core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × parse.Input)) :
    Prop :=
  ∀ {nst : inductive.Nested} {inp : parse.Input} {es : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)} {inp' : parse.Input}
    {pqs : List (U32 × RawTerm)},
    fn nst inp es = ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAt inp.t.scope.nodes nst pqs →
    (∀ x ∈ es.val, RawScoped inp.t.scope.nodes x (paramsF pqs)) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → ∀ x ∈ v.val, RawScoped inp'.t.scope.nodes x (paramsF pqs)

/-- `restore`'s loop instantiating a container template with the restored parameter arguments. -/
def RestoreLoopSpec
    (fn : inductive.Nested → parse.Input → U32 → U32 → small_args.Arguments → U32 → U32 →
      expr_ast.universe_args.UniverseArgs → U32 → U32 → U32 → U32 → Slice U32 → Slice U32 →
      core.slice.iter.Iter U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)) : Prop :=
  ∀ {n : inductive.Nested} {inp : parse.Input} {e f : U32} {args : small_args.Arguments} {n1 n2 : U32}
    {us : expr_ast.universe_args.UniverseArgs} {aux nf template template1 : U32} {s s1 : Slice U32}
    {iter : core.slice.iter.Iter U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {inp' : parse.Input} {pqs : List (U32 × RawTerm)},
    fn n inp e f args n1 n2 us aux nf template template1 s s1 iter = ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAt inp.t.scope.nodes n pqs →
    ArgsOK args → (∀ x ∈ argsVal args, RawScoped inp.t.scope.nodes x (paramsF pqs)) →
    (∀ x ∈ sliceRest iter, RawScoped inp.t.scope.nodes x (paramsF pqs)) →
    RawScoped inp.t.scope.nodes template1 (paramsF pqs) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope.nodes v (paramsF pqs)

theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

theorem sliceRest_tail_mem {α : Type} {it it' : core.slice.iter.Iter α} {x : α}
    (hrest : sliceRest it' = (sliceRest it).tail) (hx : x ∈ sliceRest it') : x ∈ sliceRest it := by
  rw [hrest] at hx
  exact List.mem_of_mem_tail hx

/-- A node of two restored children. -/
theorem restore_pair
    {restore : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)}
    (hr : RestoreSpec restore) (mk : U32 → U32 → expr_ast.Node) (rmk : RawTerm → RawTerm → RawTerm)
    (hmk : ∀ (nodes : Nat → Option expr_ast.Node) x y rx ry, RawTermDenotes nodes x rx → RawTermDenotes nodes y ry →
      RawOfNode nodes (mk x y) (rmk rx ry))
    (hfr : ∀ i rx ry, FreeIn i (rmk rx ry) → FreeIn i rx ∨ FreeIn i ry)
    {nst : inductive.Nested} {inp inp' : parse.Input} {a b : U32} {pqs : List (U32 × RawTerm)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope.nodes nst pqs)
    (ha : RawScoped inp.t.scope.nodes a (paramsF pqs)) (hb : RawScoped inp.t.scope.nodes b (paramsF pqs))
    (h : (do
      let (r, input1) ← restore nst inp a
      match r with
      | core.result.Result.Ok val =>
        let (r1, input2) ← restore nst input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i2, t1) ← term.Terms.node input2.t (mk val val1)
          ok (core.result.Result.Ok i2, { input2 with t := t1 })
        | core.result.Result.Err _ => ok (r1, input2)
      | core.result.Result.Err _ => ok (r, input1)) = ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope.nodes v (paramsF pqs) := by
  obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨hst1, hv1⟩ := hr hr1 hok hn ha
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hst1, fun v hv => by cases hv⟩
  | Ok val =>
    obtain ⟨⟨r2, inp2⟩, hr2, h⟩ := bind_eq_ok h
    obtain ⟨hst2, hv2⟩ := hr hr2 hok1 (hn.mono hx1) (hb.mono hx1 fun _ h => h)
    obtain ⟨hok2, hx2, -⟩ := hst2.grow
    cases r2 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hst1.trans hst2, fun v hv => by cases hv⟩
    | Ok val1 =>
      obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rv, hrv, hfv⟩ := hv1 val rfl
      obtain ⟨rv1, hrv1, hfv1⟩ := hv2 val1 rfl
      obtain ⟨hok3, hx3, -, hraw⟩ :=
        terms_node_store_ok hok2 (hmk _ _ _ _ _ (hrv.mono hx2) hrv1) hnode
      refine ⟨(hst1.trans hst2).trans (RestoreStep.terms ⟨hok3, hx3, terms_node_scope hnode⟩), fun v hv => ?_⟩
      cases hv
      refine ⟨_, hraw, fun i hi => ?_⟩
      rcases hfr i _ _ hi with hi | hi
      · exact hfv i hi
      · exact hfv1 i hi

/-- A node copied as it is. -/
theorem restore_leaf {inp inp' : parse.Input} {t : term.Terms} {n : expr_ast.Node} {raw : RawTerm}
    {pqs : List (U32 × RawTerm)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hg : ScopeGrow inp.t t) (hraw : RawOfNode (arenaCell t.scope.nodes) n raw)
    (hf : ∀ i, FreeIn i raw → paramsF pqs i.val)
    (h : (do
      let (i2, t1) ← term.Terms.node t n
      ok (core.result.Result.Ok i2, { inp with t := t1 })) = ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope.nodes v (paramsF pqs) := by
  obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hok1, hx1, -, hr1⟩ := terms_node_store_ok hg.1 hraw hnode
  refine ⟨(RestoreStep.terms hg).trans (RestoreStep.terms ⟨hok1, hx1, terms_node_scope hnode⟩), fun v hv => ?_⟩
  cases hv
  exact ⟨raw, hr1, hf⟩

theorem restore_ok (recmap : Slice (U32 × U32)) :
    RestoreSpec fun nst inp e => inductive.Nested.restore nst inp e recmap := by
  refine inductive.Nested.restore.fixpoint_induct recmap RestoreAllLoopSpec RestoreSpec RestoreAllSpec
    RestoreLoopSpec (by unfold RestoreAllLoopSpec; admissible_call_eq_ok) (by unfold RestoreSpec; admissible_call_eq_ok)
    (by unfold RestoreAllSpec; admissible_call_eq_ok) (by unfold RestoreLoopSpec; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro restore_all_loop restore hal hr iter nst inp out r inp' pqs h hok hn hit hout
    dsimp only at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨RestoreStep.refl hok, fun v hv => by cases hv; exact hout⟩
    | some x =>
      have hx : x ∈ sliceRest iter := List.mem_of_mem_head? ho.symm
      obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
      obtain ⟨hst1, hv1⟩ := hr hr1 hok hn (hit x hx)
      obtain ⟨hok1, hx1, -⟩ := hst1.grow
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hst1, fun v hv => by cases hv⟩
      | Ok val =>
        obtain ⟨out1, hpush, h⟩ := bind_eq_ok h
        have hout1 := vec_push_val hpush
        obtain ⟨hst2, hv2⟩ := hal h hok1 (hn.mono hx1)
          (fun y hy => (hit y (sliceRest_tail_mem hrest hy)).mono hx1 fun _ h => h)
          (fun y hy => by
            rw [hout1] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact (hout y hy).mono hx1 fun _ h => h
            · rw [List.mem_singleton.mp hy]; exact hv1 val rfl)
        exact ⟨hst1.trans hst2, hv2⟩
  · intro restore restore_all restore_loop hr hal hl nst inp e r inp' pqs h hok hn he
    dsimp only at h
    obtain ⟨⟨f, args⟩, hsp, h⟩ := bind_eq_ok h
    obtain ⟨re, hre, hfe⟩ := he
    obtain ⟨hargs, -, hargsR⟩ := terms_spine_spec hok.terms.nodesWF hre hsp
    have hargS : ∀ x ∈ argsVal args, RawScoped inp.t.scope.nodes x (paramsF pqs) := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := forall₂_mem_left' hargsR hx
      exact ⟨y, hxy, fun i hi => hfe i (freeIn_spine_arg hy hi)⟩
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    simp only [lift] at hi
    cases Result.ok_injective hi
    obtain ⟨n, -, h⟩ := bind_eq_ok h
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    rw [node_clone] at hn1
    cases Result.ok_injective hn1
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have key : (∃ t, s1 = .inl (nst, t) ∧ ScopeGrow inp.t t) ∨
        (∃ r1 inp1, s1 = .inr (r1, inp1) ∧ RestoreStep inp inp1 ∧
          ∀ v, r1 = .Ok v → RawScoped inp1.t.scope.nodes v (paramsF pqs)) := by
      cases n with
      | Const n2 us =>
        obtain ⟨i1, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨o, it⟩, -, hs1⟩ := bind_eq_ok hs1
        cases o with
        | some p =>
          obtain ⟨old, new⟩ := p
          obtain ⟨s2, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨nf, t⟩, hcon, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
          have hs3v := args_deref hargs hs3
          obtain ⟨⟨r1, inp1⟩, hr1, hs1⟩ := bind_eq_ok hs1
          obtain ⟨hokc, hxc, -, hrc⟩ := constant_store_ok hok hcon
          have hgc : ScopeGrow inp.t t := ⟨hokc, hxc, constant_scope hcon⟩
          obtain ⟨hst1, hv1⟩ := hal hr1 hokc (hn.mono hxc)
            (fun x hx => (hargS x (by rw [← hs3v]; exact hx)).mono hxc fun _ h => h)
          have hst1' := (RestoreStep.terms hgc).trans hst1
          obtain ⟨hok1, hx1, -⟩ := hst1.grow
          cases r1 with
          | Ok val =>
            obtain ⟨⟨i2, t1⟩, happs, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            obtain ⟨ras, hras, hrasF⟩ := forall₂_choose
              (R := fun x y => RawTermDenotes (arenaCell inp1.t.scope.nodes) x y)
              (Q := fun y => ∀ i, FreeIn i y → paramsF pqs i.val) (hv1 val rfl)
            obtain ⟨hok2, hx2, -, hraw⟩ :=
              apps_store_ok hok1 (hrc.mono hx1) (by simpa [alloc.vec.Vec.deref] using hras) happs
            refine .inr ⟨_, _, rfl, hst1'.trans (RestoreStep.terms ⟨hok2, hx2, apps_scope happs⟩), fun v hv => ?_⟩
            cases hv
            refine ⟨_, hraw, fun i hi => ?_⟩
            rcases freeIn_foldl_app hi with hi | ⟨x, hx, hi⟩
            · simp [FreeIn] at hi
            · exact hrasF x hx i hi
          | Err e1 =>
            cases Result.ok_injective hs1
            exact .inr ⟨_, _, rfl, hst1', fun v hv => by cases hv⟩
        | none =>
          obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨o1, it1⟩, hfind1, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
          have key3 : (∃ t1 aux nf, s3 = .inl (t1, aux, nf) ∧ ScopeGrow inp.t t1 ∧
              RawScoped t1.scope.nodes nf (paramsF pqs)) ∨ (∃ e2, s3 = .inr (.Err e2, inp)) := by
            cases o1 with
            | some p =>
              obtain ⟨k, base⟩ := p
              cases Result.ok_injective hs3
              have hmem : (k, base) ∈ nst.mapping.val := by
                have := slice_find_mem hfind1
                rwa [slice_iter_rest hi2] at this
              exact .inl ⟨inp.t, n2, base, rfl, ScopeGrow.refl hok, hn.2.2.2 _ hmem⟩
            | none =>
              obtain ⟨i3, -, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨o2, it2⟩, -, hs3⟩ := bind_eq_ok hs3
              cases o2 with
              | none =>
                cases Result.ok_injective hs3
                exact .inl ⟨inp.t, 0#u32, e, rfl, ScopeGrow.refl hok, ⟨re, hre, hfe⟩⟩
              | some t3 =>
                obtain ⟨c, old, aux⟩ := t3
                obtain ⟨i4, hi4, hs3⟩ := bind_eq_ok hs3
                obtain ⟨⟨o3, it3⟩, hfind3, hs3⟩ := bind_eq_ok hs3
                obtain ⟨r3, hr3, hs3⟩ := bind_eq_ok hs3
                unfold core.option.Option.ok_or at hr3
                cases o3 with
                | none =>
                  cases Result.ok_injective hr3
                  obtain ⟨e2, -, hs3⟩ := bind_eq_ok hs3
                  cases Result.ok_injective hs3
                  exact .inr ⟨e2, rfl⟩
                | some p =>
                  obtain ⟨k, base⟩ := p
                  cases Result.ok_injective hr3
                  have hmem : (k, base) ∈ nst.mapping.val := by
                    have := slice_find_mem hfind3
                    rwa [slice_iter_rest hi4] at this
                  obtain ⟨rb, hrb, hfb⟩ := hn.2.2.2 _ hmem
                  obtain ⟨⟨f1, args1⟩, hsp1, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨hargs1, -, hargsR1⟩ := terms_spine_spec hok.terms.nodesWF hrb hsp1
                  obtain ⟨i5, hi5, hs3⟩ := bind_eq_ok hs3
                  simp only [lift] at hi5
                  cases Result.ok_injective hi5
                  obtain ⟨n3, -, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨n4, hn4, hs3⟩ := bind_eq_ok hs3
                  rw [node_clone] at hn4
                  cases Result.ok_injective hn4
                  cases n3 with
                  | Const k1 us1 =>
                    obtain ⟨s6, -, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨⟨cf, t1⟩, hcon, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨s7, hs7, hs3⟩ := bind_eq_ok hs3
                    have hs7v := args_deref hargs1 hs7
                    obtain ⟨⟨i6, t2⟩, happs, hs3⟩ := bind_eq_ok hs3
                    cases Result.ok_injective hs3
                    obtain ⟨hokc, hxc, -, hrc⟩ := constant_store_ok hok hcon
                    obtain ⟨hok2, hx2, -, hraw⟩ := apps_store_ok hokc hrc
                      (by rw [hs7v]; exact hargsR1.imp fun _ _ h => h.mono hxc) happs
                    refine .inl ⟨t2, aux, i6, rfl,
                      ⟨hok2, hxc.trans hx2, (constant_scope hcon).trans (apps_scope happs)⟩, _, hraw, fun i hi => ?_⟩
                    rcases freeIn_foldl_app hi with hi | ⟨x, hx, hi⟩
                    · simp [FreeIn] at hi
                    · exact hfb i (freeIn_spine_arg hx hi)
                  | _ => simp at hs3
          split at hs1
          · rename_i p
            obtain ⟨t1, aux, nf⟩ := p
            simp only [Aeneas.Std.uncurry_apply_pair] at hs1
            obtain ⟨hg1, hnf⟩ : ScopeGrow inp.t t1 ∧ RawScoped t1.scope.nodes nf (paramsF pqs) := by
              rcases key3 with ⟨t1', aux', nf', hk, hg1, hnf⟩ | ⟨e2, hk⟩
              · cases hk; exact ⟨hg1, hnf⟩
              · cases hk
            split at hs1
            · obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
              have hs4v := args_deref hargs hs4
              split at hs1
              · obtain ⟨i4, -, hs1⟩ := bind_eq_ok hs1
                obtain ⟨⟨b, it4⟩, -, hs1⟩ := bind_eq_ok hs1
                simp only [Aeneas.Std.uncurry_apply_pair] at hs1
                have : ∃ e1, s1 = .inr (.Err e1, { inp with t := t1 }) := by
                  split at hs1 <;>
                  · obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
                    exact ⟨e1, (Result.ok_injective hs1).symm⟩
                obtain ⟨e1, rfl⟩ := this
                exact .inr ⟨_, _, rfl, RestoreStep.terms hg1, fun v hv => by cases hv⟩
              · obtain ⟨⟨template, inp1⟩, hb, hs1⟩ := bind_eq_ok hs1
                obtain ⟨hstb, htmpl⟩ := nested_bind_ok hg1.1 (hn.mono hg1.2.1) hnf hb
                obtain ⟨s5, hs5, hs1⟩ := bind_eq_ok hs1
                obtain ⟨iter, hiter, hs1⟩ := bind_eq_ok hs1
                unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
                cases Result.ok_injective hiter
                obtain ⟨⟨r2, inp2⟩, hr2, hs1⟩ := bind_eq_ok hs1
                cases Result.ok_injective hs1
                have hst1 := (RestoreStep.terms hg1).trans hstb
                obtain ⟨hok1, hx1, -⟩ := hst1.grow
                obtain ⟨hst2, hv2⟩ := hl hr2 hok1 (hn.mono hx1) hargs
                  (fun x hx => (hargS x hx).mono hx1 fun _ h => h)
                  (fun x hx => (hargS x (by
                    rw [← hs4v]
                    exact slice_index_to_mem hs5 x (by simpa [sliceRest] using hx))).mono hx1 fun _ h => h)
                  (htmpl.mono (ArenaExtends.refl _) fun _ h => h.elim)
                exact .inr ⟨_, _, rfl, hst1.trans hst2, hv2⟩
            · cases Result.ok_injective hs1
              exact .inl ⟨t1, rfl, hg1⟩
          · rename_i p
            cases Result.ok_injective hs1
            rcases key3 with ⟨t1', aux', nf', hk, -, -⟩ | ⟨e2, hk⟩
            · cases hk
            · cases hk
              exact .inr ⟨_, _, rfl, RestoreStep.refl hok, fun v hv => by cases hv⟩
      | _ => exact .inl ⟨inp.t, (Result.ok_injective hs1).symm, ScopeGrow.refl hok⟩
    rcases key with ⟨t, rfl, hg⟩ | ⟨r1, inp1, rfl, hst, hv⟩
    · dsimp only at h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
      cases Result.ok_injective hs2
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      obtain ⟨n3, hn3, h⟩ := bind_eq_ok h
      have hcell := arena_index_cell hg.1.terms.nodesWF hn3
      rw [cast_usize_val] at hcell
      obtain ⟨n4, hn4, h⟩ := bind_eq_ok h
      rw [node_clone] at hn4
      cases Result.ok_injective hn4
      have hre' := hre.mono hg.2.1
      have hraw := raw_inv hcell hre'
      have hst0 := RestoreStep.terms hg
      have hn' : NestedRestoreAt t.scope.nodes nst pqs := hn.mono hg.2.1
      cases n3 with
      | App a b =>
        obtain ⟨ra, rb, rfl, hra, hrb⟩ := hraw
        obtain ⟨hst, hv⟩ := restore_pair hr .App .app (fun _ _ _ _ _ hx hy => ⟨_, _, rfl, hx, hy⟩)
          (fun _ _ _ h => h) hg.1 hn' ⟨ra, hra, fun i hi => hfe i (.inl hi)⟩
          ⟨rb, hrb, fun i hi => hfe i (.inr hi)⟩ h
        exact ⟨hst0.trans hst, hv⟩
      | Lam a b =>
        obtain ⟨ra, rb, rfl, hra, hrb⟩ := hraw
        obtain ⟨hst, hv⟩ := restore_pair hr .Lam .lam (fun _ _ _ _ _ hx hy => ⟨_, _, rfl, hx, hy⟩)
          (fun _ _ _ h => h) hg.1 hn' ⟨ra, hra, fun i hi => hfe i (.inl hi)⟩
          ⟨rb, hrb, fun i hi => hfe i (.inr hi)⟩ h
        exact ⟨hst0.trans hst, hv⟩
      | Pi a b =>
        obtain ⟨ra, rb, rfl, hra, hrb⟩ := hraw
        obtain ⟨hst, hv⟩ := restore_pair hr .Pi .pi (fun _ _ _ _ _ hx hy => ⟨_, _, rfl, hx, hy⟩)
          (fun _ _ _ h => h) hg.1 hn' ⟨ra, hra, fun i hi => hfe i (.inl hi)⟩
          ⟨rb, hrb, fun i hi => hfe i (.inr hi)⟩ h
        exact ⟨hst0.trans hst, hv⟩
      | Let a b c =>
        obtain ⟨ra, rb, rc, rfl, hra, hrb, hrc⟩ := hraw
        obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
        obtain ⟨hst1, hv1⟩ := hr hr1 hg.1 hn' ⟨ra, hra, fun i hi => hfe i (.inl hi)⟩
        obtain ⟨hok1, hx1, -⟩ := hst1.grow
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hst0.trans hst1, fun v hv => by cases hv⟩
        | Ok val =>
          obtain ⟨⟨r2, inp2⟩, hr2, h⟩ := bind_eq_ok h
          obtain ⟨hst2, hv2⟩ := hr hr2 hok1 (hn'.mono hx1)
            ⟨rb, hrb.mono hx1, fun i hi => hfe i (.inr (.inl hi))⟩
          obtain ⟨hok2, hx2, -⟩ := hst2.grow
          cases r2 with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨(hst0.trans hst1).trans hst2, fun v hv => by cases hv⟩
          | Ok val1 =>
            obtain ⟨⟨r3, inp3⟩, hr3, h⟩ := bind_eq_ok h
            obtain ⟨hst3, hv3⟩ := hr hr3 hok2 ((hn'.mono hx1).mono hx2)
              ⟨rc, (hrc.mono hx1).mono hx2, fun i hi => hfe i (.inr (.inr hi))⟩
            obtain ⟨hok3, hx3, -⟩ := hst3.grow
            cases r3 with
            | Err _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨((hst0.trans hst1).trans hst2).trans hst3, fun v hv => by cases hv⟩
            | Ok val2 =>
              obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨rv, hrv, hfv⟩ := hv1 val rfl
              obtain ⟨rv1, hrv1, hfv1⟩ := hv2 val1 rfl
              obtain ⟨rv2, hrv2, hfv2⟩ := hv3 val2 rfl
              obtain ⟨hok4, hx4, -, hraw4⟩ := terms_node_store_ok hok3
                (node := .Let val val1 val2) (r := .letE rv rv1 rv2)
                ⟨_, _, _, rfl, (hrv.mono hx2).mono hx3, hrv1.mono hx3, hrv2⟩ hnode
              refine ⟨(((hst0.trans hst1).trans hst2).trans hst3).trans
                (RestoreStep.terms ⟨hok4, hx4, terms_node_scope hnode⟩), fun v hv => ?_⟩
              cases hv
              refine ⟨_, hraw4, fun i hi => ?_⟩
              rcases hi with hi | hi | hi
              · exact hfv i hi
              · exact hfv1 i hi
              · exact hfv2 i hi
      | Proj nm idx a =>
        obtain ⟨ra, rfl, hra⟩ := hraw
        obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
        obtain ⟨hst1, hv1⟩ := hr hr1 hg.1 hn' ⟨ra, hra, fun i hi => hfe i hi⟩
        obtain ⟨hok1, hx1, -⟩ := hst1.grow
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hst0.trans hst1, fun v hv => by cases hv⟩
        | Ok val =>
          obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨rv, hrv, hfv⟩ := hv1 val rfl
          obtain ⟨hok2, hx2, -, hraw2⟩ := terms_node_store_ok hok1
            (node := .Proj nm idx val) (r := .proj nm idx rv) ⟨_, rfl, hrv⟩ hnode
          refine ⟨(hst0.trans hst1).trans (RestoreStep.terms ⟨hok2, hx2, terms_node_scope hnode⟩), fun v hv => ?_⟩
          cases hv
          exact ⟨_, hraw2, hfv⟩
      | _ => exact restore_leaf hg hraw hfe h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hst, hv⟩
  · intro restore_all_loop hal nst inp es r inp' pqs h hok hn hes
    dsimp only at h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
    cases Result.ok_injective hiter
    exact hal h hok hn (fun x hx => hes x (by simpa [sliceRest] using hx))
      (fun x hx => by simp [alloc.vec.Vec.with_capacity] at hx)
  · intro restore restore_all restore_loop hr hal hl n inp e f args n1 n2 us aux nf template template1 s s1 iter
      r inp' pqs h hok hn hargs harg hit htm
    dsimp only at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      have hs3v := args_deref hargs hs3
      obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
      have hs4m := slice_index_from_mem hs4
      obtain ⟨⟨r1, inp1⟩, hr1, hs2⟩ := bind_eq_ok hs2
      obtain ⟨hst1, hv1⟩ := hal hr1 hok hn (fun x hx => harg x (by rw [← hs3v]; exact hs4m x hx))
      obtain ⟨hok1, hx1, -⟩ := hst1.grow
      obtain ⟨⟨r2, inp2⟩, hr2, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases r1 with
      | Ok val =>
        obtain ⟨⟨i, t⟩, happs, hr2⟩ := bind_eq_ok hr2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr2)
        obtain ⟨ras, hras, hrasF⟩ := forall₂_choose
          (R := fun x y => RawTermDenotes (arenaCell inp1.t.scope.nodes) x y)
          (Q := fun y => ∀ i, FreeIn i y → paramsF pqs i.val) (hv1 val rfl)
        obtain ⟨rt, hrt, hft⟩ := htm.mono hx1 (fun _ h => h)
        obtain ⟨hok2, hx2, -, hraw⟩ := apps_store_ok hok1 hrt (by simpa [alloc.vec.Vec.deref] using hras) happs
        refine ⟨hst1.trans (RestoreStep.terms ⟨hok2, hx2, apps_scope happs⟩), fun v hv => ?_⟩
        cases hv
        refine ⟨_, hraw, fun i hi => ?_⟩
        rcases freeIn_foldl_app hi with hi | ⟨x, hx, hi⟩
        · exact hft i hi
        · exact hrasF x hx i hi
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr2)
        exact ⟨hst1, fun v hv => by cases hv⟩
    | some a =>
      have ha : a ∈ sliceRest iter := List.mem_of_mem_head? ho.symm
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs3
      cases Result.ok_injective hs3
      obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
      simp only [lift] at hi
      cases Result.ok_injective hi
      obtain ⟨n3, hn3, hs2⟩ := bind_eq_ok hs2
      have hcell := arena_index_cell hok.terms.nodesWF hn3
      rw [cast_usize_val] at hcell
      obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
      cases n3 with
      | Lam x body =>
        obtain ⟨⟨r1, inp1⟩, hr1, hs4⟩ := bind_eq_ok hs4
        obtain ⟨hst1, hv1⟩ := hr hr1 hok hn (hit a ha)
        obtain ⟨hok1, hx1, -⟩ := hst1.grow
        cases r1 with
        | Ok val =>
          obtain ⟨⟨nf1, t⟩, hsub, hs4⟩ := bind_eq_ok hs4
          cases Result.ok_injective hs4
          cases Result.ok_injective hs2
          dsimp only at h
          obtain ⟨rt, hrt, hft⟩ := htm
          obtain ⟨rx, ry, rfl, -, hry⟩ := raw_inv hcell hrt
          obtain ⟨rv, hrv, hfv⟩ := hv1 val rfl
          obtain ⟨hst, hok2, hx2, hraw⟩ := terms_subst_ok hok1 (hry.mono hx1) hrv hsub
          have hx12 := hx1.trans hx2
          obtain ⟨hst3, hv3⟩ := hl h hok2 (hn.mono hx12) hargs
            (fun y hy => (harg y hy).mono hx12 fun _ h => h)
            (fun y hy => (hit y (sliceRest_tail_mem hrest hy)).mono hx12 fun _ h => h)
            ⟨_, hraw, fun i hi => by
              rcases freeIn_substBlock hi with hi | ⟨w, hw, hi⟩
              · exact hft i (Or.inr hi)
              · rw [List.mem_singleton.mp hw] at hi; exact hfv i hi⟩
          exact ⟨(hst1.trans (RestoreStep.terms ⟨hok2, hx2, hst⟩)).trans hst3, hv3⟩
        | Err e1 =>
          cases Result.ok_injective hs4
          cases Result.ok_injective hs2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hst1, fun v hv => by cases hv⟩
      | _ =>
        obtain ⟨e1, -, hs4⟩ := bind_eq_ok hs4
        cases Result.ok_injective hs4
        cases Result.ok_injective hs2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨RestoreStep.refl hok, fun v hv => by cases hv⟩

/-! ### Restoring the recursors -/

theorem termClosed_of_scoped {t : term.Terms} {e : U32} (h : RawScoped t.scope.nodes e (fun _ => False)) :
    TermClosed t e := by
  obtain ⟨raw, hr, hf⟩ := h
  exact ⟨raw, hr, freeBound_eq_zero_iff.mpr fun i hi => hf i hi⟩

theorem termClosed_mono {t t' : term.Terms} {e : U32} (h : TermClosed t e)
    (hx : ArenaExtends t.scope.nodes t'.scope.nodes) : TermClosed t' e :=
  termClosed_of_scoped (RawScoped.of_closed h hx)

theorem RowOK.scope_grow {t t' : term.Terms} {ev : env.Environment} {d : env.Decl} (h : RowOK t ev d)
    (hg : ScopeGrow t t') : RowOK t' ev d := by
  obtain ⟨-, hx, hs⟩ := hg
  have hu : t'.u = t.u := by rw [hs]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨termClosed_mono h1 hx, fun val hints hk => termClosed_mono (h2 val hints hk) hx,
    fun np ni nm nmin rules k ind r hk hm => termClosed_mono (h3 np ni nm nmin rules k ind r hk hm) hx,
    fun np ni ctors rec refl nst all res idx hk => by rw [hu]; exact h4 np ni ctors rec refl nst all res idx hk,
    h5, h6, h7, h8⟩

theorem varOK_scoped {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} {pqs : List (U32 × RawTerm)} (hv : VarOK nodes locals v q) (hq : q ∈ pqs) :
    RawScoped nodes v (paramsF pqs) := by
  obtain ⟨ty, val, hc, -, -⟩ := hv
  refine ⟨.free q.1, .free hc, fun i hi => .inr ⟨q, hq, ?_⟩⟩
  change q.1 = i at hi
  rw [hi]

/-- `Nested::restore_binders`' loop (`inductive.rs:2833-2842`) opens the parameter binders with the
parameters, restores the body and binds the parameters back. -/
theorem restore_binders_loop_ok (recmap : Slice (U32 × U32)) (n : inductive.Nested) (lambda : Bool) :
    ∀ (iter : core.slice.iter.Iter U32) (i : parse.Input) (e : U32)
      (out : (core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input),
      inductive.Nested.restore_binders_loop recmap iter n i e lambda = ok out →
      ∀ pqs, StoreOK i.t.u.levels i.t.scope → NestedRestoreAt i.t.scope.nodes n pqs →
      (∀ x ∈ sliceRest iter, x ∈ n.params.val) → RawScoped i.t.scope.nodes e (paramsF pqs) →
      RestoreStep i out.2 ∧ ∀ v, out.1 = .Ok v → RawScoped out.2.t.scope.nodes v (fun _ => False) := by
  partial_induct inductive.Nested.restore_binders_loop
  intro loop ih iter i e out h pqs hok hn hit he
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    obtain ⟨⟨r, inp1⟩, hr, h⟩ := bind_eq_ok h
    obtain ⟨hst1, hv1⟩ := restore_ok recmap hr hok hn he
    obtain ⟨hok1, hx1, -⟩ := hst1.grow
    cases r with
    | Ok val =>
      obtain ⟨⟨i1, inp2⟩, hb, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hst2, hcl⟩ := nested_bind_ok hok1 (hn.mono hx1) (hv1 val rfl) hb
      exact ⟨hst1.trans hst2, fun v hv => by cases hv; exact hcl⟩
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hst1, fun v hv => by cases hv⟩
  | some p =>
    have hp : p ∈ n.params.val := hit p (List.mem_of_mem_head? ho.symm)
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    simp only [lift] at hi1
    cases Result.ok_injective hi1
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    have hcell := arena_index_cell hok.terms.nodesWF hn1
    rw [cast_usize_val] at hcell
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨re, hre, hfe⟩ := he
    obtain ⟨q, hq, hvq⟩ := forall₂_mem_left' hn.2.1.1 hp
    obtain ⟨rp, hrp, hfp⟩ := varOK_scoped hvq hq
    have step : ∀ b rb, s1 = .inl (iter1, b) → RawTermDenotes (arenaCell i.t.scope.nodes) b rb →
        (∀ j, FreeIn j rb → paramsF pqs j.val) →
        RestoreStep i out.2 ∧ ∀ v, out.1 = .Ok v → RawScoped out.2.t.scope.nodes v (fun _ => False) := by
      intro b rb hs1' hrb hfb
      subst hs1'
      obtain ⟨⟨e1, t⟩, hsub, h⟩ := bind_eq_ok h
      obtain ⟨hst, hok1, hx1, hraw⟩ := terms_subst_ok hok hrb hrp hsub
      obtain ⟨hst2, hv2⟩ := ih _ _ _ _ h pqs hok1 (hn.mono hx1) (fun x hx => hit x (sliceRest_tail_mem hrest hx))
        ⟨_, hraw, fun j hj => by
          rcases freeIn_substBlock hj with hj | ⟨w, hw, hj⟩
          · exact hfb j hj
          · rw [List.mem_singleton.mp hw] at hj; exact hfp j hj⟩
      exact ⟨(RestoreStep.terms ⟨hok1, hx1, hst⟩).trans hst2, hv2⟩
    cases n1 with
    | Lam x b =>
      obtain ⟨rx, rb, rfl, -, hrb⟩ := raw_inv hcell hre
      exact step b rb (Result.ok_injective hs1).symm hrb fun j hj => hfe j (.inr hj)
    | Pi x b =>
      obtain ⟨rx, rb, rfl, -, hrb⟩ := raw_inv hcell hre
      exact step b rb (Result.ok_injective hs1).symm hrb fun j hj => hfe j (.inr hj)
    | _ =>
      obtain ⟨e1, -, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      exact ⟨RestoreStep.refl hok, fun v hv => by cases hv⟩

/-- `Nested::restore_binders` (`inductive.rs:2826-2842`) restores a term that mentions only parameters to
a closed term. -/
theorem restore_binders_ok {nst : inductive.Nested} {inp inp' : parse.Input} {e : U32}
    {recmap : Slice (U32 × U32)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {pqs : List (U32 × RawTerm)} (h : inductive.Nested.restore_binders nst inp e recmap = ok (r, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope.nodes nst pqs)
    (he : RawScoped inp.t.scope.nodes e (paramsF pqs)) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope.nodes v (fun _ => False) := by
  unfold inductive.Nested.restore_binders at h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨nd, -, h⟩ := bind_eq_ok h
  obtain ⟨lam, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hiter
  cases Result.ok_injective hiter
  exact restore_binders_loop_ok recmap nst lam _ _ _ _ h pqs hok hn
    (fun x hx => by simp only [sliceRest, List.drop_zero] at hx; exact hx) he

/-- `Nested::restore_recursor`'s loop (`inductive.rs:2783-2825`) restores each rule's right-hand side. -/
theorem restore_recursor_loop_ok (recmap : Slice (U32 × U32)) (self : inductive.Nested)
    (pqs : List (U32 × RawTerm)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter env.Rule) (input : parse.Input) (newrules : alloc.vec.Vec env.Rule)
      (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
        ((core.result.Result env.Decl (error_ast.Error error.Diagnostic)) × parse.Input)),
      inductive.Nested.restore_recursor_loop recmap iter self input newrules = ok out →
      StoreOK input.t.u.levels input.t.scope → NestedRestoreAt input.t.scope.nodes self pqs →
      (∀ rule ∈ iter.val, TermClosed input.t rule.rhs) → (∀ rule ∈ newrules.val, TermClosed input.t rule.rhs) →
      match out with
      | .inl (_, input2, newrules') => RestoreStep input input2 ∧ ∀ rule ∈ newrules'.val, TermClosed input2.t rule.rhs
      | .inr (r, input2) => RestoreStep input input2 ∧ ∀ d, r ≠ .Ok d := by
  partial_induct inductive.Nested.restore_recursor_loop
  intro loop ih iter input newrules out h hok hn hit hnew
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨rule, rfl, hval⟩
  · cases Result.ok_injective h
    exact ⟨RestoreStep.refl hok, hnew⟩
  · obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, it1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨ctor, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hr, h⟩ := bind_eq_ok h
    have hmem : rule ∈ iter.val := by rw [hval]; exact List.mem_cons_self
    obtain ⟨hst1, hv1⟩ := restore_binders_ok hr hok hn (RawScoped.of_closed (hit rule hmem) (ArenaExtends.refl _))
    obtain ⟨hok1, hx1, -⟩ := hst1.grow
    cases r with
    | Ok val =>
      obtain ⟨nr1, hpush, h⟩ := bind_eq_ok h
      have hnr := vec_push_val hpush
      have hrec := ih _ _ _ _ h hok1 (hn.mono hx1)
        (fun rl hrl => termClosed_mono (hit rl (by rw [hval]; exact List.mem_cons_of_mem _ hrl)) hx1)
        (fun rl hrl => by
          rw [hnr] at hrl
          rcases List.mem_append.mp hrl with hrl | hrl
          · exact termClosed_mono (hnew rl hrl) hx1
          · rw [List.mem_singleton.mp hrl]; exact termClosed_of_scoped (hv1 val rfl))
      rcases out with ⟨_, inp2, nr2⟩ | ⟨r2, inp2⟩
      · obtain ⟨hst2, hnr2⟩ := hrec
        exact ⟨hst1.trans hst2, hnr2⟩
      · obtain ⟨hst2, hne⟩ := hrec
        exact ⟨hst1.trans hst2, hne⟩
    | Err e =>
      cases Result.ok_injective h
      exact ⟨hst1, fun d hd => by cases hd⟩

/-- `Nested::restore_recursor` (`inductive.rs:2759-2825`) restores an admissible generated recursor to an
admissible recursor over the grown terms, renamed to an unreserved interned name. -/
theorem restore_recursor_ok {nst : inductive.Nested} {inp inp' : parse.Input} {d : env.Decl}
    {recmap : Slice (U32 × U32)} {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    {pqs : List (U32 × RawTerm)} (h : inductive.Nested.restore_recursor nst inp d recmap = ok (r, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope.nodes nst pqs)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2) (hd : RowOK inp.t inp.env d) :
    RestoreStep inp inp' ∧ ∀ d', r = .Ok d' → RowOK inp'.t inp.env d' := by
  unfold inductive.Nested.restore_recursor at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, it⟩, hfind, h⟩ := bind_eq_ok h
  obtain ⟨nm, hname, h⟩ := bind_eq_ok h
  have hnm : nm = d.name ∨ ∃ p ∈ recmap.val, nm = p.2 := by
    cases o with
    | none => exact .inl (Result.ok_injective hname).symm
    | some p =>
      have hp := slice_find_mem hfind
      unfold core.slice.Slice.iter at hi
      cases Result.ok_injective hi
      obtain ⟨k, new⟩ := p
      exact .inr ⟨(k, new), by simpa [sliceRest] using hp, (Result.ok_injective hname).symm⟩
  obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨hst1, hv1⟩ := restore_binders_ok hr1 hok hn (RawScoped.of_closed hd.1 (ArenaExtends.refl _))
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨hst1, fun d hd => by cases hd⟩
  | Ok val =>
    cases hk : d.kind with
    | Recursor params indices motives minors rules k induct =>
      rw [hk] at h
      obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
      unfold alloc.vec.IntoIteratorVec.into_iter at hiter
      cases Result.ok_injective hiter
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      have hloop := restore_recursor_loop_ok recmap nst pqs _ _ _ _ hs hok1 (hn.mono hx1)
        (fun rl hrl => termClosed_mono (hd.2.2.1 params indices motives minors rules k induct rl hk hrl) hx1)
        (fun rl hrl => by simp [alloc.vec.Vec.new] at hrl)
      rcases s with ⟨self1, inp2, newrules⟩ | ⟨r2, inp2⟩
      · obtain ⟨hst2, hnr⟩ := hloop
        obtain ⟨hok2, hx2, -⟩ := hst2.grow
        obtain ⟨i1, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨o1, it1⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨induct1, -, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨hst1.trans hst2, fun d' hd' => ?_⟩
        cases hd'
        refine ⟨termClosed_of_scoped ((hv1 val rfl).mono hx2 fun _ h => h), fun val hints hk' => (by cases hk'),
          fun np ni nm' nmin rls k' ind rl hk' hrl => ?_, fun np ni ctors rec refl nst' all res idx hk' => (by cases hk'),
          fun parent cparams fields hk' => (by cases hk'), fun text htext hres => ?_, ?_, fun q hk' => (by cases hk')⟩
        · cases hk'
          exact hnr rl hrl
        · rcases hnm with rfl | ⟨p, hp, rfl⟩
          · exact ⟨(hd.2.2.2.2.2.1 text htext hres).1, rfl⟩
          · exact absurd hres ((hrecmap p hp).2 text htext)
        · rcases hnm with rfl | ⟨p, hp, rfl⟩
          · exact hd.2.2.2.2.2.2.1
          · exact (hrecmap p hp).1
      · obtain ⟨hst2, hne⟩ := hloop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hst1.trans hst2, fun d' hd' => absurd hd' (hne d')⟩
    | _ =>
      rw [hk] at h
      simp at h

/-- `Nested::restore_recursors`' loop (`inductive.rs:2337-2341`). -/
theorem restore_recursors_loop_ok (recmap : Slice (U32 × U32)) (self : inductive.Nested)
    (pqs : List (U32 × RawTerm)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter env.Decl) (input : parse.Input) (restored : alloc.vec.Vec env.Decl)
      (out : (core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)) × parse.Input),
      inductive.Nested.restore_recursors_loop recmap iter self input restored = ok out →
      StoreOK input.t.u.levels input.t.scope → NestedRestoreAt input.t.scope.nodes self pqs →
      (∀ p ∈ recmap.val, RecGood input.env p.2) →
      (∀ d ∈ iter.val, RowOK input.t input.env d) → (∀ d ∈ restored.val, RowOK input.t input.env d) →
      RestoreStep input out.2 ∧ ∀ v, out.1 = .Ok v → ∀ d ∈ v.val, RowOK out.2.t input.env d := by
  partial_induct inductive.Nested.restore_recursors_loop
  intro loop ih iter input restored out h hok hn hrec hit hres
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, hval⟩
  · cases Result.ok_injective h
    exact ⟨RestoreStep.refl hok, fun v hv => by cases hv; exact hres⟩
  · obtain ⟨⟨r, input1⟩, hr, h⟩ := bind_eq_ok h
    obtain ⟨hst1, hv1⟩ := restore_recursor_ok hr hok hn hrec (hit d (by rw [hval]; exact List.mem_cons_self))
    have hg1 := hst1.grow
    have henv : input1.env = input.env := by
      obtain ⟨t, c, he, -⟩ := hst1
      rw [he]
    cases r with
    | Ok val =>
      obtain ⟨res1, hpush, h⟩ := bind_eq_ok h
      have hr1 := vec_push_val hpush
      obtain ⟨hst2, hv2⟩ := ih _ _ _ _ h hg1.1 (hn.mono hg1.2.1) (by rw [henv]; exact hrec)
        (fun d' hd' => by
          rw [henv]
          exact (hit d' (by rw [hval]; exact List.mem_cons_of_mem _ hd')).scope_grow hg1)
        (fun d' hd' => by
          rw [henv]
          rw [hr1] at hd'
          rcases List.mem_append.mp hd' with hd' | hd'
          · exact (hres d' hd').scope_grow hg1
          · rw [List.mem_singleton.mp hd']; exact hv1 val rfl)
      refine ⟨hst1.trans hst2, fun v hv d' hd' => ?_⟩
      rw [← henv]
      exact hv2 v hv d' hd'
    | Err e =>
      cases Result.ok_injective h
      exact ⟨hst1, fun v hv => by cases hv⟩

/-- The nested pass's state over the terms `t`: its parameters and container applications are scoped as
`NestedRestoreAt` states for some parameter telescope. -/
def NestedRestoreOK (t : term.Terms) (nst : inductive.Nested) : Prop :=
  ∃ pqs, NestedRestoreAt t.scope.nodes nst pqs

theorem NestedRestoreOK.mono {t t' : term.Terms} {nst : inductive.Nested} (h : NestedRestoreOK t nst)
    (hx : ArenaExtends t.scope.nodes t'.scope.nodes) : NestedRestoreOK t' nst := by
  obtain ⟨pqs, hn⟩ := h
  exact ⟨pqs, hn.mono hx⟩

/-- `Nested::restore_recursors` (`inductive.rs:2330-2341`) rewrites the generated recursors back to the
nested types: only the terms, which grow and keep their invariants, and the checking store change, and
admissible generated recursors restore to admissible recursors over the grown terms, renamed to
unreserved interned names. -/
theorem restore_recursors_ok {nst : inductive.Nested} {inp inp' : parse.Input}
    {generated restored : alloc.vec.Vec env.Decl} {recmap : Slice (U32 × U32)}
    (h : inductive.Nested.restore_recursors nst inp generated recmap = ok (.Ok restored, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hnst : NestedRestoreOK inp.t nst)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2) (hrows : ∀ d ∈ generated.val, RowOK inp.t inp.env d) :
    inp' = { inp with t := inp'.t, checks := inp'.checks } ∧ TermsGrow inp.t inp'.t ∧
      ∀ d ∈ restored.val, RowOK inp'.t inp.env d := by
  obtain ⟨pqs, hn⟩ := hnst
  unfold inductive.Nested.restore_recursors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold alloc.vec.IntoIteratorVec.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hst, hv⟩ := restore_recursors_loop_ok recmap nst pqs _ _ _ _ h hok hn hrecmap hrows
    (fun d hd => by simp [alloc.vec.Vec.new] at hd)
  obtain ⟨t, c, he, hg⟩ := hst
  change inp' = _ at he
  subst he
  exact ⟨rfl, hg.termsGrow, hv _ rfl⟩

#print axioms restore_recursors_ok

end Layered.Check
