module

public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.ProjectionReplay
public import LeapRefinement.Transfer.Twin.ScopeBackend
public import LeapRefinement.Terms.Store

/-! Source replay for the syntactic comparisons used to validate reserved declarations. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

set_option hygiene false in
local macro "nodes_recursive " value:ident : tactic => `(tactic| (
  obtain ⟨$value, midCall, call, stepRun⟩ := bind_call_ok stepRun
  have ⟨⟨used, before⟩, source⟩ := ih () _ _ _ _ call
  dsimp only at source
  rw [source packed extra levelArgs nats strs bytes legalStep, bind_ok]
  replace legalStep := allReplies_suffix (before ▸ legalStep)
))

open Lean Elab Tactic Meta in
local elab "reduce_view_match" : tactic => withMainContext do
  let goal ← getMainGoal
  let some eqn := (← instantiateMVars (← goal.getType)).consumeMData.eq?
    | throwError "expected a source equation"
  let lhs := eqn.2.1.consumeMData
  let args := lhs.getAppArgs
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do throwError "expected a bind"
  let first := args[args.size - 2]!.consumeMData
  let reduced ← whnfR first
  if reduced == first then throwError "node match did not reduce"
  let lhs := mkAppN lhs.getAppFn (args.set! (args.size - 2) reduced)
  let type ← mkEq lhs eqn.2.2
  liftMetaTactic1 fun goal => goal.change type (checkDefEq := false)

set_option hygiene false in
local macro "nodes_equal_branch" : tactic => `(tactic| (
  reduce_view_match
  obtain ⟨b, middle, cmp, stepRun⟩ := bind_body_ok stepRun
  have source := scope_backend.Storage.nodes_equal_flat_src
    packed.base extra.base levelArgs.base nats.base strs.base bytes.base legalR cmp
  rw [source, bind_ok, bind_ok]
  have eq := Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
  subst step
  exact (MBody.evalWith_lift_ok dispatch).1
))

-- Unfolding the node-view dispatch checks each pair of head constructors.
theorem verified_structural.same_src {s : scope_backend.Storage} {a b : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF s.packed) (extra : ArenaWF s.extra)
    (levelArgs : ArenaWF s.level_args) (nats : ArenaWF s.nats) (strs : ArenaWF s.strs)
    (bytes : ArenaWF s.byte_arrays)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_structural.same s a b).eval
      (Twin.Body.Kernel.verified_structural.same s a b).entry q = ok (out, rest)) :
    verified_structural.same s a b = ok out := by
  rw [Twin.Body.Kernel.verified_structural.same.eq_body] at run
  let spec := Function.const Unit fun (p : scope_backend.Storage × U32 × U32)
      (cursor : Cursor pureSignature) (out : Bool) (tail : Cursor pureSignature) =>
    (∃ pre, cursor = pre ++ tail) ∧
      (ArenaWF p.1.packed → ArenaWF p.1.extra → ArenaWF p.1.level_args →
        ArenaWF p.1.nats → ArenaWF p.1.strs → ArenaWF p.1.byte_arrays →
        AllReplies (LegalReply pureSessionProgram.closures o) cursor →
        verified_structural.same p.1 p.2.1 p.2.2 = ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (s, a, b) q out rest run).2 packed extra levelArgs nats strs bytes legal
  intro member ⟨s, a, b⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro packed extra levelArgs nats strs bytes legal
  rw [verified_structural.same.eq_def]
  by_cases same : a = b
  · rw [ite_eq_left same]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)).1
  rw [ite_eq_right same]
  replace run := (evalWith_dite_neg same).symm.trans run
  obtain ⟨lhs, midL, viewL, run⟩ := bind_body_ok run
  have left : s.view_node a = ok lhs := scope_backend.Storage.view_node_src packed extra legal viewL
  rw [left, bind_ok]
  obtain ⟨usedL, preL⟩ := body_prefix _ _ viewL
  have legalL := allReplies_suffix (preL ▸ legal)
  obtain ⟨rhs, midR, viewR, run⟩ := bind_body_ok run
  have right : s.view_node b = ok rhs := scope_backend.Storage.view_node_src packed extra legalL viewR
  rw [right, bind_ok]
  obtain ⟨usedR, preR⟩ := body_prefix _ _ viewR
  have legalR := allReplies_suffix (preR ▸ legalL)
  obtain ⟨step, midStep, stepRun, dispatch⟩ := MBody.evalWith_bind_ok run
  have legalDispatch : AllReplies (LegalReply pureSessionProgram.closures o) midStep :=
    allReplies_suffix ((member_prefix (fun i x q w mid call => (ih i x q w mid call).1)
      _ _ stepRun).choose_spec ▸ legalR)
  have legalStep := legalR
  cases lhs
  case' neg.App => cases rhs
  case' neg.Lam => cases rhs
  case' neg.Pi => cases rhs
  case' neg.Let => cases rhs
  case' neg.Proj => cases rhs
  all_goals try nodes_equal_branch
  all_goals reduce_view_match
  case App.App | Lam.Lam | Pi.Pi =>
    have eq := Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
    subst step
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨sameFirst, midFirst, firstCall, dispatch⟩ := bind_call_ok dispatch
    obtain ⟨⟨used, pre⟩, firstSource⟩ := ih () _ _ _ _ firstCall
    dsimp only at firstSource
    rw [firstSource packed extra levelArgs nats strs bytes legalDispatch, bind_ok]
    by_cases first : sameFirst = true
    · rw [ite_eq_left first]
      replace dispatch := (evalWith_dite_pos first).symm.trans dispatch
      exact (ih () _ _ _ _ (MBody.evalWith_call_ok dispatch)).2
        packed extra levelArgs nats strs bytes (allReplies_suffix (pre ▸ legalDispatch))
    · rw [ite_eq_right first]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_neg first).symm.trans dispatch)).1
  case Let.Let =>
    nodes_recursive testFirst
    by_cases first : testFirst = true
    · rw [ite_eq_left first]
      replace stepRun := (evalWith_dite_pos first).symm.trans stepRun
      nodes_recursive testSecond
      by_cases second : testSecond = true
      · rw [ite_eq_left second]
        replace stepRun := (evalWith_dite_pos second).symm.trans stepRun
        nodes_recursive testThird
        have eq := Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
        subst step
        rw [bind_ok]
        exact (MBody.evalWith_lift_ok dispatch).1
      · rw [ite_eq_right second, bind_ok]
        have eq := Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg second).symm.trans stepRun)).1
        subst step
        exact (MBody.evalWith_lift_ok dispatch).1
    · rw [ite_eq_right first, bind_ok]
      have eq := Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg first).symm.trans stepRun)).1
      subst step
      exact (MBody.evalWith_lift_ok dispatch).1
  case Proj.Proj =>
    split
    next names =>
      replace stepRun := (evalWith_dite_pos names).symm.trans stepRun
      split
      next indices =>
        replace stepRun := (evalWith_dite_pos indices).symm.trans stepRun
        nodes_recursive test
        have eq := Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
        subst step
        rw [bind_ok]
        exact (MBody.evalWith_lift_ok dispatch).1
      next indices =>
        rw [bind_ok]
        have eq := Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg indices).symm.trans stepRun)).1
        subst step
        exact (MBody.evalWith_lift_ok dispatch).1
    next names =>
      rw [bind_ok]
      have eq := Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg names).symm.trans stepRun)).1
      subst step
      exact (MBody.evalWith_lift_ok dispatch).1

theorem term.Terms.same_structure_src {t : term.Terms} {a b : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (levelArgs : ArenaWF t.scope.level_args) (nats : ArenaWF t.scope.nats) (strs : ArenaWF t.scope.strs)
    (bytes : ArenaWF t.scope.byte_arrays)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.same_structure t a b).eval
      (Twin.Body.Kernel.term.Terms.same_structure t a b).entry q = ok (out, rest)) :
    t.same_structure a b = ok out := by
  rw [Twin.Body.Kernel.term.Terms.same_structure.eq_body] at run
  rw [term.Terms.same_structure.eq_def]
  exact verified_structural.same_src packed extra levelArgs nats strs bytes legal run

private theorem builtins.ctors_match_loop_src {ev : env.Environment} {ctors : Slice U32}
    {expected : builtins.Ctors} {i : Usize} {o : Option InputId}
    {q rest : Cursor pureSignature} {out : Sum Unit Unit}
    (names : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.ctors_match_loop ctors ev expected i).eval
      (Twin.Body.Kernel.builtins.ctors_match_loop ctors ev expected i).entry q = ok (out, rest)) :
    builtins.ctors_match_loop ctors ev expected i = ok out := by
  rw [Twin.Body.Kernel.builtins.ctors_match_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice U32 × env.Environment × builtins.Ctors × Usize)
      q (out : Sum Unit Unit) (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.names → AllReplies (LegalReply pureSessionProgram.closures o) q →
        builtins.ctors_match_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok out)
    _ ?_ () (ctors, ev, expected, i) q out rest run names legal
  intro _ ⟨ctors, ev, expected, i⟩ cc ih cursor out tail run names legal
  rw [builtins.ctors_match_loop.eq_def]
  by_cases more : i < ctors.len
  · rw [ite_eq_left more]
    replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨arena, arenaRun, run⟩ := bind_lift_ok run
    have same : arena = ev.names := (Result.ok_injective arenaRun).symm
    subst arena
    rw [arenaRun, bind_ok]
    iterate 2
      obtain ⟨_, pureRun, run⟩ := bind_lift_ok run
      try dsimp only at pureRun
      rw [pureRun, bind_ok]
    obtain ⟨nm, mid, read, run⟩ := bind_body_ok run
    have sourceRead : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names _ = ok nm :=
      arena_index_transfer .ArcStr names.base legal read
    rw [sourceRead, bind_ok]
    iterate 2
      obtain ⟨_, pureRun, run⟩ := bind_lift_ok run
      try dsimp only at pureRun
      rw [pureRun, bind_ok]
    obtain ⟨mismatch, differs, run⟩ := bind_lift_ok run
    rw [differs, bind_ok]
    by_cases different : mismatch = true
    · rw [ite_eq_left different]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos different).symm.trans run)).1
    rw [ite_eq_right different]
    replace run := (evalWith_dite_neg different).symm.trans run
    obtain ⟨next, nextRun, run⟩ := bind_lift_ok run
    dsimp only at nextRun
    rw [nextRun, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    exact ih () (ctors, ev, expected, next) mid out tail (MBody.evalWith_call_ok run)
      names (allReplies_suffix (pre ▸ legal))
  · rw [ite_eq_right more]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1

/-- Constructor tag validation reads the same name cells as the source. -/
theorem builtins.ctors_match_src {ev : env.Environment} {ctors : Slice U32}
    {expected : builtins.Ctors} {o : Option InputId}
    {q rest : Cursor pureSignature} {out : Bool}
    (names : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.ctors_match ev ctors expected).eval
      (Twin.Body.Kernel.builtins.ctors_match ev ctors expected).entry q = ok (out, rest)) :
    builtins.ctors_match ev ctors expected = ok out := by
  rw [Twin.Body.Kernel.builtins.ctors_match.eq_body] at run
  rw [builtins.ctors_match.eq_def]
  obtain ⟨n, lengthRun, run⟩ := body_bind_lift_ok run
  dsimp only
  rw [lengthRun, bind_ok]
  by_cases different : (ctors.len != n) = true
  · rw [ite_eq_left different]
    exact (body_lift_ok ((body_dite_pos different).symm.trans run)).1
  rw [ite_eq_right different]
  replace run := (body_dite_neg different).symm.trans run
  obtain ⟨step, _, loop, run⟩ := body_bind_ok run
  rw [builtins.ctors_match_loop_src names legal loop, bind_ok]
  cases step <;> exact (body_lift_ok run).1

end Leap.Host.Transfer
