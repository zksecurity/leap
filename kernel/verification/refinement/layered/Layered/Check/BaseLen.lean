import Layered.Check.TermsPrivExt

/-! The scope backend's writes keep the store's base length `base_len`, which only forking a store sets. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

open Lean Elab Tactic Meta in
/-- Close `X.base_len = Y.base_len` by reflexivity or by chaining backward from `X` through recorded equations
`X.base_len = Z.base_len`. -/
partial def baseLenChain (fuel : Nat) : TacticM Unit := withMainContext do
  if fuel == 0 then throwError "base_len_chain: no chain"
  evalTactic (← `(tactic| try subst_vars))
  evalTactic (← `(tactic| try dsimp only [foundStore, stepStore]))
  if (← getUnsolvedGoals).isEmpty then return
  try
    evalTactic (← `(tactic| rfl))
    return
  catch _ => pure ()
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let t ← instantiateMVars ld.type
    let some (_, lhs, _) := t.eq? | continue
    unless lhs.isAppOf ``scope_backend.Storage.base_len do continue
    let c ← Term.exprToSyntax ld.toExpr
    let saved ← saveState
    try
      evalTactic (← `(tactic| refine Eq.trans $c ?_))
      baseLenChain (fuel - 1)
      return
    catch _ => saved.restore
  throwError m!"base_len_chain: no chain for {← getMainGoal}"

/-- Chain the base-length equations recorded in the context. -/
elab "base_len_chain" : tactic => baseLenChain 12

/-- Close `r.base_len = s.base_len` for each return `h : Result.ok x = Result.ok r` of an unwound call, from the
recorded base lengths of its sub-calls. -/
macro "base_len_close " h:ident : tactic => `(tactic| (
  subst_pairs
  all_goals cases Result.ok_injective $h:ident
  all_goals base_len_chain))

private theorem pack_and_push_base_len {s : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.pack_and_push s node mt = Result.ok r) : r.2.base_len = s.base_len := by
  exact (pack_and_push_growth h).baseLen

private theorem push_node_slow_base_len {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.push_node_slow s node leaf = Result.ok r) : r.2.base_len = s.base_len := by
  unfold scope_backend.Storage.push_node_slow at h
  wind_using h [pack_and_push_base_len]
  all_goals first | exact pack_and_push_base_len h | base_len_close h

private theorem storage_node_base_len {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {leaf useHints : Bool} {o : Option U32}
    (h : scope_backend.Storage.node s nd leaf useHints = Result.ok (o, s')) :
    s'.base_len = s.base_len := by
  exact (storage_node_growth h).baseLen

private theorem construct_base_len {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {levels : verified_arena.Arena level_ast.Univ} {o : Option U32}
    (h : scope_backend.Storage.construct s nd levels = Result.ok (o, s')) : s'.base_len = s.base_len := by
  unfold scope_backend.Storage.construct at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact storage_node_base_len h
  · cases Result.ok_injective h; rfl

private theorem bound_candidates_base_len (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (i1 : U32) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi =
      Result.ok out → (foundStore s out).base_len = s.base_len := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | base_len_close h

private theorem bound_candidates_base_len' {s : scope_backend.Storage} {i : U32} {hash : U64} {tag : U32}
    {ph : alloc.sync.Arc hint_index.HintIndex} {i1 : U32} {hi : hint_index.HintIndex} {iter} {out}
    (h : scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi = Result.ok out) :
    (foundStore s out).base_len = s.base_len :=
  bound_candidates_base_len s i hash tag ph i1 hi iter out h

-- The bound interner unfolds the packed hint and append paths.
private theorem intern_bound_loop0_base_len (s : scope_backend.Storage) (i : U32) (hash : U64)
    (tag : U32) :
    ∀ next r, scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok r →
      r.2.base_len = s.base_len := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next r h
  wind_using h [push_node_slow_base_len, bound_candidates_base_len']
  all_goals first | exact ih _ _ h | base_len_close h

private theorem intern_binary_loop0_base_len (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out → (stepStore out).base_len = s.base_len := by
  intro next out h
  exact (intern_binary_loop0_growth' h).baseLen

private theorem intern_binary_loop0_base_len' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool} {next}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out) : (stepStore out).base_len = s.base_len :=
  intern_binary_loop0_base_len s kind binder tw a b len hash tag ib next out h

private theorem intern_bound_base_len {s : scope_backend.Storage} {i : U32}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_bound s i = Result.ok r) : r.2.base_len = s.base_len := by
  unfold scope_backend.Storage.intern_bound at h
  wind_using h []
  exact intern_bound_loop0_base_len _ _ _ _ _ _ h

private theorem intern_binary_base_len {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_binary s kind binder tw a b = Result.ok r) : r.2.base_len = s.base_len := by
  unfold scope_backend.Storage.intern_binary at h
  wind_using h [intern_binary_loop0_base_len']
  all_goals base_len_close h

private theorem storage_intern_base_len {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    s'.base_len = s.base_len := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  wind_using h []
  all_goals first
    | exact intern_bound_base_len h
    | exact intern_binary_base_len h
    | exact storage_node_base_len h
    | base_len_close h

private theorem store_intern_base_len {s : scope_backend.Storage} {sh : scope_store.Shape}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok r) :
    r.2.base_len = s.base_len :=
  storage_intern_base_len (o := r.1) h

private theorem save_block_base_len {s s' : scope_backend.Storage} {e d r : U32}
    (run : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e d r = .ok s') :
    s'.base_len = s.base_len := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at run
  wind_using run []
  base_len_close run

private theorem save_subst_base_len {s s' : scope_backend.Storage} {e v d r : U32}
    (run : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = .ok s') :
    s'.base_len = s.base_len := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at run
  wind_using run []
  all_goals base_len_close run

-- The scope traversal unfolds every node shape and its recursive returns.
private theorem scope_shift_base_len (amount : U32) :
    ∀ (s : scope_backend.Storage) (e cutoff : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e cutoff amount = .ok out →
        out.2.base_len = s.base_len := by
  partial_induct verified_scope_engine.shift
  intro go ih s e cutoff out h
  wind_using h [store_intern_base_len]
  all_goals rec_steps go (ih _ _ _ _)
  all_goals base_len_close h

private theorem scope_shift_base_len' {s : scope_backend.Storage} {e cutoff amount : U32}
    {out : Option U32 × scope_backend.Storage}
    (h : verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e cutoff amount = .ok out) :
    out.2.base_len = s.base_len :=
  scope_shift_base_len amount s e cutoff out h

-- Block substitution unfolds each node shape and its memo updates.
private theorem scope_block_base_len :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d = .ok out →
        out.2.base_len = s.base_len := by
  partial_induct verified_scope_engine.block
  intro go ih s e d out h
  wind_using h [scope_shift_base_len', store_intern_base_len, save_block_base_len]
  all_goals rec_steps go (ih _ _ _ _)
  all_goals base_len_close h

-- Single substitution unfolds each node shape and its memo updates.
private theorem scope_subst_base_len (v : U32) :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e v d = .ok out →
        out.2.base_len = s.base_len := by
  partial_induct verified_scope_engine.subst
  intro go ih s e d out h
  wind_using h [scope_shift_base_len', store_intern_base_len, save_subst_base_len]
  all_goals rec_steps go (ih _ _ _ _)
  all_goals base_len_close h

private theorem scope_single_base_len {s s' : scope_backend.Storage} {e v d : U32}
    {o : Option U32} (run : scope_backend.Storage.single s e v d = .ok (o, s')) :
    s'.base_len = s.base_len :=
  scope_subst_base_len v s e d (o, s') run

private theorem scope_set_arguments_base_len {s s' : scope_backend.Storage} {vs : alloc.vec.Vec U32}
    (run : scope_backend.Storage.set_arguments s vs = .ok s') : s'.base_len = s.base_len := by
  unfold scope_backend.Storage.set_arguments at run
  wind_using run []
  all_goals base_len_close run

private theorem scope_block_base_len' {s : scope_backend.Storage} {e d : U32}
    {out : Option U32 × scope_backend.Storage}
    (run : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d = .ok out) :
    out.2.base_len = s.base_len :=
  scope_block_base_len s e d out run

private theorem scope_many_base_len {s s' : scope_backend.Storage} {e : U32} {vs : alloc.vec.Vec U32}
    {o : Option U32} (run : scope_backend.Storage.many s e vs = .ok (o, s')) :
    s'.base_len = s.base_len := by
  unfold scope_backend.Storage.many at run
  wind_using run [scope_set_arguments_base_len]
  all_goals first
    | exact scope_single_base_len run
    | (have hb := scope_block_base_len' run; base_len_chain)
    | base_len_close run

theorem terms_node_base_len {t : term.Terms} {nd : expr_ast.Node} {out : U32 × term.Terms}
    (run : term.Terms.node t nd = .ok out) : out.2.scope.base_len = t.scope.base_len := by
  unfold term.Terms.node at run
  obtain ⟨⟨o, sc⟩, construct, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact construct_base_len construct

theorem terms_subst_many_base_len {t t' : term.Terms} {e r : U32} {vs : Slice U32}
    (run : term.Terms.subst_many t e vs = .ok (r, t')) : t'.scope.base_len = t.scope.base_len := by
  unfold term.Terms.subst_many term.scope_adapter.many at run
  dsimp only at run
  split at run
  · obtain ⟨v, _, run⟩ := bind_eq_ok run
    unfold term.scope_adapter.single at run
    obtain ⟨⟨o, sc⟩, step, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact scope_single_base_len step
  · obtain ⟨v, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨o, sc⟩, step, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact scope_many_base_len step

private theorem subst_level_scope {t b : term.Terms} {e : U32} {ps us : Slice U32} {i : U32}
    (call : term.Terms.subst_level t e ps us = Result.ok (i, b)) : b.scope = t.scope := by
  unfold term.Terms.subst_level at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rfl

private theorem subst_level_base_len' {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    (call : term.Terms.subst_level t e ps us = Result.ok r) : r.2.scope.base_len = t.scope.base_len := by
  rw [subst_level_scope (i := r.1) call]

private theorem subst_levels_loop_scope (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = Result.ok out → out.1.scope = t.scope := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; rfl
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (ih next t' v' out call).trans (subst_level_scope sub)

private theorem subst_levels_base_len {t : term.Terms} {ls ps us : Slice U32}
    {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r) :
    r.2.scope.base_len = t.scope.base_len := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨t1, v1⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rw [subst_levels_loop_scope ps us iter t _ (t1, v1) loop]

private theorem instantiate_go_base_len (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      out.2.1.scope.base_len = t.scope.base_len := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out h
  unwind h using [subst_level_base_len', subst_levels_base_len, terms_node_base_len]
  all_goals rec_steps go (ih _ _ _ _)
  all_goals base_len_close h

private theorem instantiate_go_base_len' {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstMap}
    {out : U32 × term.Terms × InstMap}
    (call : term.Terms.instantiate_levels.go t e ps us cache = Result.ok out) :
    out.2.1.scope.base_len = t.scope.base_len :=
  instantiate_go_base_len ps us t e cache out call

theorem terms_instantiate_levels_base_len {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = Result.ok (i, b)) : b.scope.base_len = a.scope.base_len := by
  unfold term.Terms.instantiate_levels at call
  wind_using call [instantiate_go_base_len']
  all_goals base_len_close call


theorem terms_subst_base_len {t t' : term.Terms} {e v r : U32}
    (h : term.Terms.subst t e v = .ok (r, t')) :
    t'.scope.base_len = t.scope.base_len := by
  unfold term.Terms.subst term.Terms.subst_at term.scope_adapter.single at h
  obtain ⟨⟨o, sc⟩, step, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact scope_single_base_len step

private theorem abstract_range_go_base_len (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = Result.ok out →
      out.2.1.scope.base_len = t.scope.base_len := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  unwind h using [terms_node_base_len]
  all_goals steps_with (ih _ _ _ _ _)
  all_goals base_len_close h

theorem terms_abstract_range_base_len {t₁ t₂ : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) : t₂.scope.base_len = t₁.scope.base_len := by
  unfold term.Terms.abstract_range at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact abstract_range_go_base_len _ _ _ _ _ _ hgo

private theorem close_atom_base_len (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (res : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom
        scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = Result.ok res →
      res.2.base_len = s.base_len := by
  intro s e depth res h
  exact (close_atom_growth' h).baseLen

private theorem close_atom_base_len' {s : scope_backend.Storage} {e target depth : U32}
    {res : Option U32 × scope_backend.Storage}
    (h : verified_scope_engine.close_atom
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = Result.ok res) :
    res.2.base_len = s.base_len :=
  close_atom_base_len target s e depth res h

private theorem adapter_close_base_len {t t' : term.Terms} {e var depth r : U32}
    (h : term.scope_adapter.close t e var depth = Result.ok (r, t')) : t'.scope.base_len = t.scope.base_len := by
  unfold term.scope_adapter.close scope_backend.Storage.close at h
  unwind h using [terms_node_base_len, close_atom_base_len']
  base_len_close h

theorem terms_abstract_free_base_len {t₁ t₂ : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) : t₂.scope.base_len = t₁.scope.base_len := by
  unfold term.Terms.abstract_free at h
  unwind h
  all_goals first | exact adapter_close_base_len h | base_len_close h

end Layered.Check
