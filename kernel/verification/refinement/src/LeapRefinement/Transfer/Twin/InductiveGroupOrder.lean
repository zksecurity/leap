module

public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.FixedInputReplay
public import LeapRefinement.Transfer.Twin.NestedKeyReplay
meta import Layered.Check.Unwind

/-! Legal-reply transfers for ordering the groups of a nested inductive block. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms

namespace Leap.Host.Transfer

private abbrev OrderWork :=
  (inductive.Nested × parse.Input × alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec Usize)) ⊕
    error_ast.Error error.Diagnostic

private abbrev worklistInput (input : parse.Input) (out : OrderWork) : Prop :=
  match out with
  | .inl p => p.2.1 = input
  | .inr _ => True

/-- The constructor worklist only changes the dependency counts and their users. -/
private theorem order_worklist_keeps_input (n : inductive.Nested) (input : parse.Input)
    (ngroups : Usize)
    (groupOf : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global)
    (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool) (g : Usize)
    (ctor : inductive.Ctor) (iter : core.slice.iter.Iter inductive.Ctor) (fromGroup : Usize) :
    ∀ ret waiting users seen (out : OrderWork),
      inductive.Nested.group_order_loop0_loop1_loop2 ret n input ngroups groupOf ordinary ownPrefix g
        waiting users ctor iter fromGroup seen = Result.ok out → worklistInput input out := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop2
  intro loop ih ret waiting users seen out run
  unwind run
  all_goals first
    | (cases Result.ok_injective run; exact trivial)
    | (cases Result.ok_injective run; rfl)
    | exact ih _ _ _ _ _ run

/-- The dependency-worklist scan keeps the input returned to the next constructor. -/
private theorem order_worklist_input_eq
    {input : parse.Input} {ret : alloc.vec.Vec U32} {n : inductive.Nested} {ngroups : Usize}
    {groupOf : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {ordinary : alloc.vec.Vec Bool} {ownPrefix : Bool} {g : Usize} {waiting : alloc.vec.Vec Usize}
    {users : alloc.vec.Vec (alloc.vec.Vec Usize)} {ctor : inductive.Ctor}
    {iter : core.slice.iter.Iter inductive.Ctor} {fromGroup : Usize}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {out : Sum (inductive.Nested × parse.Input × alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec Usize))
      (error_ast.Error error.Diagnostic)}
    (run : inductive.Nested.group_order_loop0_loop1_loop2 ret n input ngroups groupOf ordinary ownPrefix g
      waiting users ctor iter fromGroup seen = Result.ok out) :
    match out with
    | .inl p => p.2.1 = input
    | .inr _ => True := by
  cases out <;>
    exact order_worklist_keeps_input n input ngroups groupOf ordinary ownPrefix g ctor iter fromGroup
      ret waiting users seen _ run


private abbrev GroupMap := std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev GroupError := error_ast.Error error.Diagnostic
private abbrev GroupUsers := alloc.vec.Vec (alloc.vec.Vec Usize)
private abbrev CtorIter := core.slice.iter.Iter inductive.Ctor

private def GroupOrderReads (s : parse.Input) : Prop :=
  FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base ∧
  FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.extra.base ∧
  FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base

/-- Replay the constructor-dependency scan followed by the topological sort. -/
theorem inductive.Nested.group_order_loop0_loop1_src
    {n : inductive.Nested} {input : parse.Input} {ngroups : Usize}
    {groupOf : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {ordinary : alloc.vec.Vec Bool} {ownPrefix : Bool} {g : Usize} {waiting : alloc.vec.Vec Usize}
    {users : alloc.vec.Vec (alloc.vec.Vec Usize)} {iter : core.slice.iter.Iter inductive.Ctor}
    {out : Sum (error_ast.Error error.Diagnostic) (alloc.vec.Vec Usize)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record input.t.scope.extra.base)
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.group_order_loop0_loop1
      n input ngroups groupOf ordinary ownPrefix g waiting users iter).eval
      (Twin.Body.Kernel.inductive.Nested.group_order_loop0_loop1
        n input ngroups groupOf ordinary ownPrefix g waiting users iter).entry q = .ok (out, rest)) :
    inductive.Nested.group_order_loop0_loop1 n input ngroups groupOf ordinary ownPrefix g waiting users iter =
      .ok out := by
  rw [Twin.Body.Kernel.inductive.Nested.group_order_loop0_loop1.eq_body] at run
  let spec (_ : Unit) (p : inductive.Nested × parse.Input × Usize × GroupMap ×
      alloc.vec.Vec Bool × Bool × Usize × alloc.vec.Vec Usize × GroupUsers × CtorIter)
      (cursor : Cursor pureSignature) (out : Sum GroupError (alloc.vec.Vec Usize)) (_ : Cursor pureSignature) :=
    let (n, input, ngroups, groupOf, ordinary, ownPrefix, g, waiting, users, iter) := p
    GroupOrderReads input → AllReplies (LegalReply pureClosures own) cursor →
      inductive.Nested.group_order_loop0_loop1 n input ngroups groupOf ordinary ownPrefix g waiting users iter =
        Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (n, input, ngroups, groupOf, ordinary, ownPrefix, g, waiting, users, iter)
    q out rest run ⟨packed, extra, names⟩ legal
  intro _ ⟨n, input, ngroups, groupOf, ordinary, ownPrefix, g, waiting, users, iter⟩
    calls ih cursor out tail run wf legal
  dsimp only at wf run ⊢
  rw [inductive.Nested.group_order_loop0_loop1.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none =>
    dsimp only at run ⊢
    obtain ⟨phase, _, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨_, _, _⟩, firstOrder, step⟩ := bind_lift_ok step
    simp only [firstOrder, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨_, order⟩, secondOrder, step⟩ := bind_lift_ok step
    simp only [secondOrder, bind_ok, Aeneas.Std.uncurry_apply_pair]
    iterate 2
      obtain ⟨_, pureStep, step⟩ := bind_lift_ok step
      rw [pureStep, bind_ok]
    obtain ⟨count, countEq, step⟩ := bind_lift_ok step
    rw [countEq, bind_ok]
    by_cases cyclic : order.len < count
    · rw [ite_eq_left cyclic]
      replace step := (evalWith_dite_pos cyclic).symm.trans step
      obtain ⟨arena, arenaEq, step⟩ := bind_lift_ok step
      have namesEq : arena = input.env.names := (Result.ok_injective arenaEq).symm
      subst arena
      rw [arenaEq, bind_ok]
      obtain ⟨_, firstEq, step⟩ := bind_lift_ok step
      rw [firstEq, bind_ok]
      obtain ⟨idx, indexEq, step⟩ := bind_lift_ok step
      rw [indexEq, bind_ok]
      obtain ⟨text, _, read, step⟩ := bind_body_ok step
      have textEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names idx = .ok text :=
        arena_index_transfer .ArcStr wf.2.2 legal read
      rw [textEq, bind_ok]
      rw [(MBody.evalWith_lift_ok step).1, bind_ok]
      cases phase with
      | inl failure => exact (MBody.evalWith_lift_ok run).1
      | inr payload =>
        have phaseEq := (MBody.evalWith_lift_ok step).1
        iterate 5
          obtain ⟨_, _, phaseEq⟩ := bind_eq_ok phaseEq
        cases Result.ok_injective phaseEq
    · rw [ite_eq_right cyclic]
      replace step := (evalWith_dite_neg cyclic).symm.trans step
      have phaseEq := (MBody.evalWith_lift_ok step).1
      rw [phaseEq, bind_ok]
      by_cases usesPrefix : ownPrefix = true
      · rw [ite_eq_left usesPrefix] at phaseEq
        cases phase with
        | inl failure => exact (MBody.evalWith_lift_ok run).1
        | inr payload =>
          obtain ⟨_, _, impossible⟩ := bind_eq_ok phaseEq
          cases Result.ok_injective impossible
      · rw [ite_eq_right usesPrefix] at phaseEq
        cases Result.ok_injective phaseEq
        exact (MBody.evalWith_lift_ok run).1
  | some ctor =>
    dsimp only at run ⊢
    obtain ⟨phase, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨found, foundEq, step⟩ := bind_lift_ok step
    rw [foundEq, bind_ok]
    cases found with
    | none =>
      dsimp only at step ⊢
      have phaseEq := (MBody.evalWith_lift_ok step).1
      rw [phaseEq, bind_ok]
      cases Result.ok_injective phaseEq
      have sameCursor := (MBody.evalWith_lift_ok step).2
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run) wf (sameCursor ▸ legal)
    | some fromGroup =>
      dsimp only at step ⊢
      obtain ⟨ordinaryGroup, ordinaryEq, step⟩ := bind_lift_ok step
      rw [ordinaryEq, bind_ok]
      by_cases inGraph : ordinaryGroup = true
      · rw [ite_eq_left inGraph]
        replace step := (evalWith_dite_pos inGraph).symm.trans step
        iterate 2
          obtain ⟨_, pureStep, step⟩ := bind_lift_ok step
          rw [pureStep, bind_ok]
        obtain ⟨returned, nextCursor, worklist, step⟩ := bind_body_ok step
        have returnedEq := inductive.Nested.group_order_loop0_loop1_loop2_src wf.1 wf.2.1 legal worklist
        rw [returnedEq, bind_ok]
        have phaseEq := (MBody.evalWith_lift_ok step).1
        rw [phaseEq, bind_ok]
        cases returned with
        | inr failure =>
          cases Result.ok_injective phaseEq
          exact (MBody.evalWith_lift_ok run).1
        | inl payload =>
          obtain ⟨n', input', waiting', users'⟩ := payload
          have sameInput : input' = input :=
            order_worklist_input_eq returnedEq
          subst input'
          cases Result.ok_injective phaseEq
          obtain ⟨_, pre⟩ := body_prefix _ _ worklist
          have sameCursor := (MBody.evalWith_lift_ok step).2
          exact ih () _ _ _ _ (MBody.evalWith_call_ok run) wf
            (sameCursor ▸ allReplies_suffix (pre ▸ legal))
      · rw [ite_eq_right inGraph]
        replace step := (evalWith_dite_neg inGraph).symm.trans step
        have phaseEq := (MBody.evalWith_lift_ok step).1
        rw [phaseEq, bind_ok]
        cases Result.ok_injective phaseEq
        have sameCursor := (MBody.evalWith_lift_ok step).2
        exact ih () _ _ _ _ (MBody.evalWith_call_ok run) wf (sameCursor ▸ legal)

private structure GroupScanReads (s : parse.Input) : Prop where
  packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base
  extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.extra.base
  args : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord s.t.scope.level_args.base
  nats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord s.t.scope.nats.base
  strs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord s.t.scope.strs.base
  bytes : FlatBaseOK alloc.sync.ArcVecU8.Insts.Leap_kernelStoragePageRecord s.t.scope.byte_arrays.base
  levels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord s.t.u.levels.base
  decls : ∀ fm, s.env.decls.deref.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  names : ArenaWF s.env.names

/-- Replay the group scan and check each container's parameter prefix. -/
theorem inductive.Nested.group_order_loop0_src {n : inductive.Nested} {input : parse.Input} {ngroups : Usize}
    {groupOf : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {ordinary : alloc.vec.Vec Bool} {ownPrefix : Bool} {g : Usize}
    {out : core.result.Result (alloc.vec.Vec Usize) (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record input.t.scope.extra.base)
    (args : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord input.t.scope.level_args.base)
    (nats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord input.t.scope.nats.base)
    (strs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord input.t.scope.strs.base)
    (bytes : FlatBaseOK alloc.sync.ArcVecU8.Insts.Leap_kernelStoragePageRecord input.t.scope.byte_arrays.base)
    (levels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord input.t.u.levels.base)
    (decls : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (names : ArenaWF input.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.group_order_loop0 n input ngroups groupOf ordinary ownPrefix g).eval
      (Twin.Body.Kernel.inductive.Nested.group_order_loop0 n input ngroups groupOf ordinary ownPrefix g).entry q =
        .ok (out, rest)) :
    inductive.Nested.group_order_loop0 n input ngroups groupOf ordinary ownPrefix g = .ok out := by
  rw [Twin.Body.Kernel.inductive.Nested.group_order_loop0.eq_body] at run
  let spec (_ : Unit) (p : inductive.Nested × parse.Input × Usize × GroupMap × alloc.vec.Vec Bool × Bool × Usize)
      (cursor : Cursor pureSignature) (out : core.result.Result (alloc.vec.Vec Usize) GroupError)
      (_ : Cursor pureSignature) :=
    let (n, input, ngroups, groupOf, ordinary, ownPrefix, g) := p
    GroupScanReads input → AllReplies (LegalReply pureClosures own) cursor →
      inductive.Nested.group_order_loop0 n input ngroups groupOf ordinary ownPrefix g = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (n, input, ngroups, groupOf, ordinary, ownPrefix, g)
    q out rest run ⟨packed, extra, args, nats, strs, bytes, levels, decls, names⟩ legal
  intro _ ⟨n, input, ngroups, groupOf, ordinary, ownPrefix, g⟩ calls ih cursor out tail run wf legal
  dsimp only at wf run ⊢
  rw [inductive.Nested.group_order_loop0.eq_def]
  by_cases more : g < ngroups
  · rw [ite_eq_left more]
    replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨_, nextEq, run⟩ := bind_lift_ok run
    simp only [nextEq, bind_ok]
    obtain ⟨_, endEq, run⟩ := bind_lift_ok run
    simp only [nextEq, bind_ok] at endEq
    rw [endEq, bind_ok]
    obtain ⟨firstIdx, firstEq, run⟩ := bind_lift_ok run
    rw [firstEq, bind_ok]
    obtain ⟨_, mapEq, run⟩ := bind_lift_ok run
    rw [mapEq, bind_ok]
    obtain ⟨secondIdx, secondEq, run⟩ := bind_lift_ok run
    have same := Result.ok_injective (secondEq.symm.trans firstEq)
    subst secondIdx
    rw [bind_ok]
    obtain ⟨⟨_, _⟩, mapping, run⟩ := bind_lift_ok run
    simp only [mapping, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨head, params⟩, _, spine, run⟩ := bind_body_ok run
    have spineEq := term.Terms.spine_src wf.packed wf.extra legal spine
    simp only [spineEq, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre⟩ := body_prefix _ _ spine
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨storage, storageEq, run⟩ := bind_lift_ok run
    have sameStorage : storage = input.t.scope := (Result.ok_injective storageEq).symm
    subst storage
    rw [storageEq, bind_ok]
    obtain ⟨node, _, view, run⟩ := bind_body_ok run
    have viewEq := scope_backend.Storage.view_node_flat_src wf.packed wf.extra legal view
    rw [viewEq, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ view
    replace legal := allReplies_suffix (pre ▸ legal)
    cases node <;> dsimp only at run ⊢
    all_goals try exact (MBody.evalWith_lift_ok run).1
    rename_i container args
    obtain ⟨decl, _, read, run⟩ := bind_body_ok run
    have declEq := env.Environment.get_src wf.decls wf.names legal read
    rw [declEq, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    cases decl with
    | Err error => exact (MBody.evalWith_lift_ok run).1
    | Ok row =>
      dsimp only at run ⊢
      generalize kindEq : row.kind = kind at run ⊢
      cases kind <;> dsimp only at run ⊢
      all_goals try exact (MBody.evalWith_lift_ok run).1
      rename_i numParams numIndices ctors recursive nested all result index isImp isK hasProj hasEta hasLarge
      obtain ⟨usesOwnPrefix, nextCursor, check, run⟩ := MBody.evalWith_bind_ok run
      have prefixReplay :
          (if nested = 0#usize then do
            let args ← params.as_slice
            let b ← inductive.Nested.has_own_prefix input.t all.deref args
            if b then Result.ok true else Result.ok ownPrefix
           else Result.ok ownPrefix) = .ok usesOwnPrefix ∧
          AllReplies (LegalReply pureClosures own) nextCursor := by
        by_cases primary : nested = 0#usize
        · rw [ite_eq_left primary]
          replace check := (evalWith_dite_pos primary).symm.trans check
          obtain ⟨_, sliceEq, check⟩ := bind_lift_ok check
          rw [sliceEq, bind_ok]
          obtain ⟨_, _, prefixRun, check⟩ := bind_body_ok check
          rw [inductive.Nested.has_own_prefix_src wf.packed wf.extra wf.args wf.nats wf.strs wf.bytes wf.levels
            legal prefixRun, bind_ok]
          obtain ⟨prefixEq, cursorEq⟩ := MBody.evalWith_lift_ok check
          obtain ⟨_, consumed⟩ := body_prefix _ _ prefixRun
          exact ⟨prefixEq, cursorEq ▸ allReplies_suffix (consumed ▸ legal)⟩
        · rw [ite_eq_right primary]
          obtain ⟨prefixEq, cursorEq⟩ := MBody.evalWith_lift_ok
            ((evalWith_dite_neg primary).symm.trans check)
          exact ⟨prefixEq, cursorEq ▸ legal⟩
      rw [prefixReplay.1, bind_ok]
      obtain ⟨_, pushEq, run⟩ := bind_lift_ok run
      rw [pushEq, bind_ok]
      obtain ⟨again, addEq, run⟩ := bind_lift_ok run
      have same := Result.ok_injective (addEq.symm.trans nextEq)
      subst again
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run) wf prefixReplay.2
  · rw [ite_eq_right more]
    replace run := (evalWith_dite_neg more).symm.trans run
    iterate 3
      obtain ⟨_, stepEq, run⟩ := bind_lift_ok run
      rw [stepEq, bind_ok]
    obtain ⟨_, _, scan, run⟩ := bind_body_ok run
    rw [inductive.Nested.group_order_loop0_loop1_src wf.packed wf.extra wf.names.base legal scan, bind_ok]
    exact (MBody.evalWith_lift_ok run).1

/-- Return the same group order or cycle error as the source on legal replies. -/
theorem inductive.Nested.group_order_src {n : inductive.Nested} {input : parse.Input}
    {out : core.result.Result (alloc.vec.Vec Usize) (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record input.t.scope.extra.base)
    (args : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord input.t.scope.level_args.base)
    (nats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord input.t.scope.nats.base)
    (strs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord input.t.scope.strs.base)
    (bytes : FlatBaseOK alloc.sync.ArcVecU8.Insts.Leap_kernelStoragePageRecord input.t.scope.byte_arrays.base)
    (levels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord input.t.u.levels.base)
    (decls : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (names : ArenaWF input.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.group_order n input).eval
      (Twin.Body.Kernel.inductive.Nested.group_order n input).entry q = .ok (out, rest)) :
    n.group_order input = .ok out := by
  rw [Twin.Body.Kernel.inductive.Nested.group_order.eq_body] at run
  rw [inductive.Nested.group_order.eq_def]
  dsimp only
  obtain ⟨_, mapEq, run⟩ := body_bind_lift_ok run
  rw [mapEq, bind_ok]
  exact inductive.Nested.group_order_loop0_src packed extra args nats strs bytes levels decls names legal run

end Leap.Host.Transfer
