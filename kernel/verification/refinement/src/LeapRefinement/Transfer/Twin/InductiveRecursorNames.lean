module

public import LeapRefinement.Transfer.Twin.InductiveFront

/-! Legal-reply transfer for the recursor names of nested inductive groups. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms

namespace Leap.Host.Transfer

private abbrev RecursorIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)

private abbrev RecursorResult :=
  core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32)) (error_ast.Error error.Diagnostic)

private def RecursorReads (ev : env.Environment) : Prop :=
  NameBasesOK ev ∧ (∀ fm, ev.decls.deref.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)

private theorem RecursorReads.after_name {before after : env.Environment} {pre r : U32}
    {part : Str} (wf : RecursorReads before) (run : before.str_name pre part = .ok (r, after)) :
    RecursorReads after := by
  obtain ⟨⟨names, keys, intern, nameMap⟩, decls⟩ := wf
  have frame := str_name_backing run
  have declsEq : after.decls = before.decls := congrArg (·.2.2.2.2) frame
  exact ⟨nameBacking_reads frame names keys intern nameMap, declsEq.symm ▸ decls⟩

/-- Intern both recursor names and check collisions before each recursive call. -/
theorem inductive.Nested.recursor_names_loop_src {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)}
    {n : inductive.Nested} {input out : parse.Input}
    {aux : alloc.vec.Vec U32} {recMap : alloc.vec.Vec (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32)) (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (intern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (nameMap : ∀ fm, input.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : (∀ current, input.views.current = some current → FlatBaseOK Accessors.GetKind.VecU64.kind.record input.views.closures))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.recursor_names_loop inds ctors iter n input aux recMap).eval
      (Twin.Body.Kernel.inductive.Nested.recursor_names_loop inds ctors iter n input aux recMap).entry q =
        .ok ((r, out), rest)) :
    inductive.Nested.recursor_names_loop inds ctors iter n input aux recMap = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.Nested.recursor_names_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × Slice inductive.Ctor × RecursorIter × inductive.Nested × parse.Input ×
      alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32))
      (cursor : Cursor pureSignature) (out : RecursorResult × parse.Input) (_ : Cursor pureSignature) :=
    let (inds, ctors, iter, n, input, aux, recMap) := p
    RecursorReads input.env → (∀ current, input.views.current = some current → FlatBaseOK Accessors.GetKind.VecU64.kind.record input.views.closures) →
      AllReplies (LegalReply pureClosures own) cursor →
      inductive.Nested.recursor_names_loop inds ctors iter n input aux recMap = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (inds, ctors, iter, n, input, aux, recMap)
    q (r, out) rest run ⟨⟨names, keys, intern, nameMap⟩, decls⟩ closures legal
  intro _ ⟨inds, ctors, iter, n, input, aux, recMap⟩ calls ih cursor out tail run wf closure legal
  dsimp only at wf closure run ⊢
  rw [inductive.Nested.recursor_names_loop.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    obtain ⟨idx, ind⟩ := p
    dsimp only at run ⊢
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨old, e⟩, _, oldRun, run⟩ := bind_body_ok run
    have oldEq := env.Environment.str_name_src wf.1.1 wf.1.2.1 wf.1.2.2.1 wf.1.2.2.2 legal oldRun
    have wfOld := wf.after_name oldEq
    obtain ⟨_, preOld⟩ := body_prefix _ _ oldRun
    have legalOld := allReplies_suffix (preOld ▸ legal)
    rw [oldEq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    iterate 6
      obtain ⟨_, stepEq, run⟩ := bind_lift_ok run
      rw (occs := .pos [1]) [stepEq, bind_ok]
    obtain ⟨⟨new, e'⟩, _, newRun, run⟩ := bind_body_ok run
    have newEq := env.Environment.str_name_src wfOld.1.1 wfOld.1.2.1 wfOld.1.2.2.1 wfOld.1.2.2.2
      legalOld newRun
    have wfNew := wfOld.after_name newEq
    obtain ⟨_, preNew⟩ := body_prefix _ _ newRun
    have legalNew := allReplies_suffix (preNew ▸ legalOld)
    rw [newEq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    iterate 2
      obtain ⟨_, stepEq, run⟩ := bind_lift_ok run
      rw [stepEq, bind_ok]
    obtain ⟨⟨display, nextInput⟩, _, displayRun, run⟩ := bind_body_ok run
    obtain ⟨displayEq, frame, views⟩ := inductive.recursor_display_replay wfNew.1 legalNew displayRun
    have declEq : nextInput.env.decls = e'.decls := congrArg (·.2.2.2.2) frame
    have wfNext : RecursorReads nextInput.env :=
      ⟨nameBacking_reads frame wfNew.1.1 wfNew.1.2.1 wfNew.1.2.2.1 wfNew.1.2.2.2, declEq.symm ▸ wfNew.2⟩
    have cl : (∀ current, nextInput.views.current = some current → FlatBaseOK Accessors.GetKind.VecU64.kind.record nextInput.views.closures) := by
      rw [views]; exact closure
    obtain ⟨_, preDisplay⟩ := body_prefix _ _ displayRun
    have legal0 := allReplies_suffix (preDisplay ▸ legalNew)
    rw [displayEq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨taken, _, run0, run⟩ := bind_body_ok run
    have eq0 := env.Environment.taken_src wfNext.2 wfNext.1.2.1 legal0 run0
    obtain ⟨_, pre0⟩ := body_prefix _ _ run0
    have legal1 := allReplies_suffix (pre0 ▸ legal0)
    rw [eq0, bind_ok]
    by_cases collision : taken = true
    · rw [ite_eq_left collision]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos collision).symm.trans run)).1
    rw [ite_eq_right collision]
    replace run := (evalWith_dite_neg collision).symm.trans run
    obtain ⟨declared, _, run1, run⟩ := bind_body_ok run
    have eq1 := parse.views.Input.declared_src (fun _ hm => by cases Result.ok_injective hm; exact wfNext.2) cl legal1 run1
    obtain ⟨_, pre1⟩ := body_prefix _ _ run1
    have legal2 := allReplies_suffix (pre1 ▸ legal1)
    rw [eq1, bind_ok]
    by_cases collision : declared = true
    · rw [ite_eq_left collision]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos collision).symm.trans run)).1
    rw [ite_eq_right collision]
    replace run := (evalWith_dite_neg collision).symm.trans run
    obtain ⟨reserved, _, run2, run⟩ := bind_body_ok run
    have eq2 := parse.views.Input.visible_reservation_src wfNext.1.2.1 wfNext.2 cl legal2 run2
    obtain ⟨_, pre2⟩ := body_prefix _ _ run2
    have legal3 := allReplies_suffix (pre2 ▸ legal2)
    rw [eq2, bind_ok]
    by_cases collision : reserved = true
    · rw [ite_eq_left collision]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos collision).symm.trans run)).1
    rw [ite_eq_right collision]
    replace run := (evalWith_dite_neg collision).symm.trans run
    obtain ⟨_, itEq3, run⟩ := bind_lift_ok run
    rw [itEq3, bind_ok]
    obtain ⟨⟨displayInd, _⟩, _, run3, run⟩ := bind_body_ok run
    have eq3 := StdModel.any.i1377568272_src legal3 run3
    obtain ⟨_, pre3⟩ := body_prefix _ _ run3
    have legal4 := allReplies_suffix (pre3 ▸ legal3)
    rw [eq3, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases collision : displayInd = true
    · rw [ite_eq_left collision]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos collision).symm.trans run)).1
    rw [ite_eq_right collision]
    replace run := (evalWith_dite_neg collision).symm.trans run
    obtain ⟨_, itEq4, run⟩ := bind_lift_ok run
    rw [itEq4, bind_ok]
    obtain ⟨⟨displayCtor, _⟩, _, run4, run⟩ := bind_body_ok run
    have eq4 := StdModel.any.i3317020224_src legal4 run4
    obtain ⟨_, pre4⟩ := body_prefix _ _ run4
    have legal5 := allReplies_suffix (pre4 ▸ legal4)
    rw [eq4, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases collision : displayCtor = true
    · rw [ite_eq_left collision]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos collision).symm.trans run)).1
    rw [ite_eq_right collision]
    replace run := (evalWith_dite_neg collision).symm.trans run
    obtain ⟨_, sliceEq, run⟩ := bind_lift_ok run
    rw [← itEq3, sliceEq, bind_ok]
    obtain ⟨⟨former, _⟩, formerEq, run⟩ := bind_lift_ok run
    rw [formerEq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases collision : former = true
    · rw [ite_eq_left collision]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos collision).symm.trans run)).1
    rw [ite_eq_right collision]
    replace run := (evalWith_dite_neg collision).symm.trans run
    obtain ⟨_, sliceEq, run⟩ := bind_lift_ok run
    rw [sliceEq, bind_ok]
    obtain ⟨⟨ctor, _⟩, ctorEq, run⟩ := bind_lift_ok run
    rw [ctorEq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases collision : ctor = true
    · rw [ite_eq_left collision]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos collision).symm.trans run)).1
    rw [ite_eq_right collision]
    replace run := (evalWith_dite_neg collision).symm.trans run
    obtain ⟨_, auxEq, run⟩ := bind_lift_ok run
    rw [auxEq, bind_ok]
    obtain ⟨_, mapEq, run⟩ := bind_lift_ok run
    rw [mapEq, bind_ok]
    exact ih () _ _ _ _ (MBody.evalWith_call_ok run) wfNext cl legal5

/-- Replay the nested recursor-name scan starting from the public recursor names. -/
theorem inductive.Nested.recursor_names_src {n : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {input out : parse.Input}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32)) (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (intern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (nameMap : ∀ fm, input.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : (∀ current, input.views.current = some current → FlatBaseOK Accessors.GetKind.VecU64.kind.record input.views.closures))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.recursor_names n input inds ctors recnames).eval
      (Twin.Body.Kernel.inductive.Nested.recursor_names n input inds ctors recnames).entry q = .ok ((r, out), rest)) :
    n.recursor_names input inds ctors recnames = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.Nested.recursor_names.eq_body] at run
  rw [inductive.Nested.recursor_names.eq_def]
  obtain ⟨_, namesEq, run⟩ := body_bind_lift_ok run
  rw [namesEq, bind_ok]
  dsimp only
  iterate 3
    obtain ⟨_, stepEq, run⟩ := body_bind_lift_ok run
    rw [stepEq, bind_ok]
  exact inductive.Nested.recursor_names_loop_src names keys intern nameMap decls closures legal run

/-- `validate_all`'s formatting closure (`inductive.rs:1041`): when no declaration was found, it reads the
captured name from the environment's names arena to format the unknown-constant error; the rest is pure
formatting. -/
theorem
    inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once_src
    {c : inductive.validate_all.closure} {u : Unit}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : String}
    (hw : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c.1.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        c u).eval
      (Leap.Host.Twin.Body.Kernel.inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        c u).entry q = ok (r, rest)) :
    inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once c u = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once.eq_body] at h
  unfold inductive.validate_all.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
  change Std.bind (env.Environment.impl.names c.1) _ = ok r
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  have haEq : a = c.1.names := (Result.ok_injective ha).symm
  subst haEq
  rw [ha]
  rw [bind_ok]
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi]
  rw [bind_ok]
  obtain ⟨args, mid, hr, h⟩ := body_bind_ok h
  have hr' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c.1.names i = ok args :=
    Leap.Host.Accessors.arena_index_transfer .ArcStr hw hq hr
  rw [hr']
  rw [bind_ok]
  exact (body_lift_ok h).1

/-- `Iterator::any` over the `fresh_universe` predicate closure on a legal cursor: the predicate reads the captured
environment's names arena, and every step preserves the captured environment, so the same flat backing carries
through the loop. -/
theorem StdModel.any.i2652679222_src {self : core.slice.iter.Iter U32}
    {p : inductive.fresh_universe.closure} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × core.slice.iter.Iter U32}
    (hw : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord p.1.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.StdModel.any.i2652679222.LeapRefinement.Host.Twin.Bodies.L002_1 self p).eval
      (Leap.Host.Twin.Body.StdModel.any.i2652679222.LeapRefinement.Host.Twin.Bodies.L002_1 self p).entry q =
        ok (r, rest)) :
    StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
      inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool self p = ok r := by
  rw [Leap.Host.Twin.Body.StdModel.any.i2652679222.LeapRefinement.Host.Twin.Bodies.L002_1.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (x : core.slice.iter.Iter U32 × inductive.fresh_universe.closure)
      (q' : Cursor pureSignature) (r' : Bool × core.slice.iter.Iter U32) _ =>
      FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord x.2.1.names.base →
      AllReplies (LegalReply pureClosures own) q' →
      StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
        inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool x.1 x.2 = ok r')
    _ ?_ () (self, p) q r rest h hw hq
  intro _ ⟨it', p'⟩ callCore hcall q' r' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  obtain ⟨⟨item, self_it⟩, ha, hrun⟩ := bind_lift_ok hrun
  unfold StdModel.any
  have ha' : (core.iter.traits.iterator.IteratorSliceIter U32).next it' = ok (item, self_it) := ha
  rw [ha', bind_ok]
  dsimp only at hrun ⊢
  cases item with
  | none =>
    exact (MBody.evalWith_lift_ok hrun).1
  | some val =>
    obtain ⟨a1, mid1, hcm, hrun⟩ := bind_body_ok hrun
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hcm
    have hq1 := allReplies_suffix (hu1 ▸ hq')
    have hcm' : inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut p' val = ok a1 :=
      inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut_src hw' hq' hcm
    have ha12 : a1.2 = p' := by
      unfold inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut at hcm'
      obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
      obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
      obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
      obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
      obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
      cases Result.ok_injective hcm'
      rfl
    change (inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut p' val >>=
      fun (keep, p1) => if keep = true then ok (true, self_it)
        else StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
          inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool self_it p1) = ok r'
    rw [hcm', Aeneas.Std.bind_tc_ok]
    dsimp only
    by_cases hb : a1.1 = true
    · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
      simp only [hb, ↓reduceIte]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact hcall () (self_it, a1.2) mid1 r' mid' (MBody.evalWith_call_ok hrun) (ha12 ▸ hw') hq1

/-- A returning pure run of `inductive::fresh_universe_loop` on a cursor of legal replies gives the source
equation. The loop iterates the predicate over the slice and, on each collision, builds a new candidate from
`"u_"` and the decimal index and recurses in tail position; the captured environment is unchanged throughout. -/
theorem inductive.fresh_universe_loop_src {ps : Slice U32} {env1 : env.Environment}
    {s : String} {idx : U64} {own : Option InputId} {q rest : Cursor pureSignature} {r : String}
    (hw : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.fresh_universe_loop ps env1 s idx).eval
      (Leap.Host.Twin.Body.Kernel.inductive.fresh_universe_loop ps env1 s idx).entry q =
        ok (r, rest)) :
    inductive.fresh_universe_loop ps env1 s idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.fresh_universe_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice U32 × env.Environment × String × U64)
      (q : Cursor pureSignature) (w : String) (_ : Cursor pureSignature) =>
        FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord p.2.1.names.base →
        AllReplies (LegalReply pureClosures own) q →
        inductive.fresh_universe_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)
    _ ?_ () (ps, env1, s, idx) q r rest h hw hq
  intro _ ⟨ps', env', s', idx'⟩ cc ih q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [inductive.fresh_universe_loop]
  obtain ⟨i', h1, hrun⟩ := bind_lift_ok hrun
  rw [h1, bind_ok]
  obtain ⟨a, mid1, hany, hrun⟩ := bind_body_ok hrun
  have hany' : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool i' (env', s') = ok a :=
    StdModel.any.i2652679222_src hw' hq' hany
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hany
  have hq1 := allReplies_suffix (hu1 ▸ hq')
  rw [hany', bind_ok]
  obtain ⟨b0, it1⟩ := a
  dsimp only at hrun ⊢
  by_cases hb : b0 = true
  · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
    simp only [hb]
    obtain ⟨s1, h2, hrun⟩ := bind_lift_ok hrun
    rw [h2, bind_ok]
    obtain ⟨s2, h3, hrun⟩ := bind_lift_ok hrun
    rw [h3, bind_ok]
    obtain ⟨idx1, h4, hrun⟩ := bind_lift_ok hrun
    rw [h4, bind_ok]
    exact ih () (ps', env', s2, idx1) mid1 w' mid' (MBody.evalWith_call_ok hrun) hw' hq1
  · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
    simp only [hb]
    exact (MBody.evalWith_lift_ok hrun).1

end Leap.Host.Transfer
