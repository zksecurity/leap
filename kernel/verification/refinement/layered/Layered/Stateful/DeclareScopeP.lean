import Layered.Check.UniverseScopeFrame
import Layered.Check.Unwind
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.ReadOnlyLoopReplay
import LeapRefinement.Transfer.Twin.VerifiedLevelScope
import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Replay universe-mask reads and both fast universe-scope closures. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev FastMaskClosure := parse.Input.params_within_fast.closure
private abbrev FastMaskResult := (Bool × Bool × U128) × FastMaskClosure × FastMaskClosure

private theorem fast_mask_call_src {f : FastMaskClosure} {us : Slice U32} {out : FastMaskResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : ArenaWF f.1) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once f us).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once f us).entry q = Result.ok (out, rest)) :
    parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once f us = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once.eq_body] at run
  rcases f with ⟨arena, ids, masks, mask⟩
  erw [parse.Input.params_within_fast.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32TupleBoolBoolU128.call_once.eq_def]
  dsimp only at run
  change (Aeneas.Std.bind (parse.check_level_masks us arena masks ids mask) _) = _
  obtain ⟨⟨_, _, _⟩, _, scan, run⟩ := body_bind_ok run
  erw [parse.check_level_masks_src wf.base legal scan, bind_ok]
  exact (body_lift_ok run).1

private theorem fast_mask_packed_src {s : scope_backend.Storage} {p : scope_backend.PackedNode}
    {f : FastMaskClosure} {out : FastMaskResult} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF f.1) (args : ArenaWF s.level_args)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure s p f).eval
      (Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure s p f).entry q = Result.ok (out, rest)) :
    scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure s p f = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure.eq_body] at run
  rcases f with ⟨arena, ids, masks, mask⟩
  erw [scope_backend.Storage.with_const_universe_args_from_packed0TupleBoolBoolU128params_within_fastclosure.eq_def]
  dsimp only at run
  change (Aeneas.Std.bind (p.decode_const_levels) _) = _
  obtain ⟨tag, decode, run⟩ := body_bind_lift_ok run
  erw [decode, bind_ok]
  cases tag <;> dsimp only at run ⊢
  case' Pooled =>
    obtain ⟨_, _, read, run⟩ := body_bind_ok run
    erw [scope_backend.Storage.level_args_at_src args legal read, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
  all_goals
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    erw [slice, bind_ok]
    obtain ⟨_, _, scan, run⟩ := body_bind_ok run
    erw [fast_mask_call_src levels legal scan, bind_ok]
    exact (body_lift_ok run).1

/-- Compute the constant’s universe mask from its levels using the fast scope-check closure. -/
theorem fast_mask_view_src {s : scope_backend.StorageView} {e : U32}
    {f : FastMaskClosure} {out : FastMaskResult} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF f.1) (packed : ArenaWF s.storage.packed) (args : ArenaWF s.storage.level_args)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure s e f).eval
      (Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure s e f).entry q = Result.ok (out, rest)) :
    scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure s e f = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure.eq_body] at run
  rcases f with ⟨arena, ids, masks, mask⟩
  erw [scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure.eq_def]
  dsimp only at run
  change (Aeneas.Std.bind (scope_backend.StorageView.packed_ref s e) _) = _
  obtain ⟨_, _, read, run⟩ := body_bind_ok run
  erw [scope_backend.StorageView.packed_ref_src packed legal read, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  obtain ⟨_, _, scan, run⟩ := body_bind_ok run
  erw [fast_mask_packed_src levels args (allReplies_suffix (pre ▸ legal)) scan, bind_ok]
  exact (body_lift_ok run).1

/-- Replay the same mask computation in the other fast scope-check loop. -/
theorem fast_mask_view_alt_src {s : scope_backend.StorageView} {e : U32}
    {f : parse.Input.params_within_fast.closure_1} {out : FastMaskResult} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF f.1) (packed : ArenaWF s.storage.packed) (args : ArenaWF s.storage.level_args)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_1 s e f).eval
      (Twin.Body.Kernel.scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_1 s e f).entry q = Result.ok (out, rest)) :
    scope_backend.StorageView.with_const_universe_args0TupleBoolBoolU128params_within_fastclosure_1 s e f = Result.ok out := by
  exact fast_mask_view_src levels packed args legal run

/-- Read the polymorphic bit and dispatch to the parameter mask loop. -/
theorem parse.Input.params_within_fast_of_loop_src
    {s : parse.Input} {root : U32} {params : Slice U32} {out : Bool × parse.Input}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed)
    (loopSrc : ∀ {it : core.slice.iter.Iter U32} {x : Sum (Bool × parse.Input) parse.Input}
        {q rest : Cursor pureSignature}, AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.parse.Input.params_within_fast_loop0 params s root 0#u128 it).eval
        (Twin.Body.Kernel.parse.Input.params_within_fast_loop0 params s root 0#u128 it).entry q =
        Result.ok (x, rest) →
      parse.Input.params_within_fast_loop0 params s root 0#u128 it = Result.ok x)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast s root params).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast s root params).entry q = Result.ok (out, rest)) :
    s.params_within_fast root params = Result.ok out := by
  rw [Twin.Body.Kernel.parse.Input.params_within_fast.eq_body] at run
  rw [parse.Input.params_within_fast.eq_def]
  obtain ⟨storage, derefRun, run⟩ := body_bind_lift_ok run
  have eq : storage = s.t.scope := (Result.ok_injective derefRun).symm
  subst storage
  rw [derefRun, bind_ok]
  obtain ⟨poly, _, read, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.polymorphic_at_src packed legal read, bind_ok]
  by_cases polymorphic : poly = true
  · rw [ite_eq_left polymorphic]
    replace run := (body_dite_pos polymorphic).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
    rw [iter, bind_ok]
    obtain ⟨_, _, scan, run⟩ := body_bind_ok run
    rw [loopSrc (allReplies_suffix (pre ▸ legal)) scan, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right polymorphic]
    exact (body_lift_ok ((body_dite_neg polymorphic).symm.trans run)).1

private abbrev FastLoopArgs :=
  parse.Input × U32 × U128 × U16 × Bool × Usize × scope_backend.StorageView × U16 × U16 × U128 × U16 × scope_backend.Storage

#decompose Leap.Host.Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop1 FastScan.twin_split
  argArg 4 (lam 2 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full))))))) => FastScan.twinSome

#decompose FastScan.twinSome FastScan.twinSome_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))) => FastScan.twinPending

#decompose FastScan.twinPending FastScan.twinPending_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full))))))))) => FastScan.twinSort
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 5 (lam 2 (full))))))))) => FastScan.twinConst
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 9 (lam 3 (full))))))))) => FastScan.twinLet
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 10 (lam 3 (full))))))))) => FastScan.twinProj
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full))))))))))))) => FastScan.twinPair
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (full)))))))) => FastScan.twinTail

#decompose parse.Input.params_within_fast_loop0_loop1 FastScan.source_split
  letAt 1 (branch 1 (full)) => FastScan.sourceSome

#decompose FastScan.sourceSome FastScan.sourceSome_split
  afterLets (branch 0 (full)) => FastScan.sourcePending

#decompose FastScan.sourcePending FastScan.sourcePending_split
  letAt 3 (branch 0 (full)) => FastScan.sourceSort
  letAt 3 (branch 1 (full)) => FastScan.sourceConst
  letAt 3 (branch 5 (full)) => FastScan.sourceLet
  letAt 3 (branch 6 (full)) => FastScan.sourceProj
  letAt 5 (branch 0 (full)) => FastScan.sourcePair
  letRange 4 3 => FastScan.sourceTail

private abbrev ScanLegal (o : Option InputId) := AllReplies (LegalReply pureSessionProgram.closures o)

/-- A twin polymorphism read replays the source read and leaves a legal suffix. -/
private theorem scan_poly {α : Type} {I : Type} {In Out : I → Type} {cc : ∀ i, In i → Core pureSignature (Out i)}
    {sv : scope_backend.StorageView} {x : U32} {g : Bool → MBody pureSignature I In Out α}
    {o : Option InputId} {q rest : Cursor pureSignature} {y : α}
    (wf : TermStoreWF sv.storage) (legal : ScanLegal o q)
    (run : ((MBody.ofBody (Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at sv x)).bind g).evalWith cc
      ((MBody.ofBody (Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at sv x)).bind g).entry q = ok (y, rest)) :
    ∃ b mid, sv.polymorphic_at x = ok b ∧ ScanLegal o mid ∧ (g b).evalWith cc (g b).entry mid = ok (y, rest) := by
  obtain ⟨b, mid, read, run⟩ := bind_body_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  exact ⟨b, mid, scope_backend.StorageView.polymorphic_at_src wf.packed legal read,
    allReplies_suffix (pre ▸ legal), run⟩

private theorem FastScan.twinSort_src {cc} {p : FastLoopArgs} {idx : Usize} {todo : alloc.vec.Vec U32}
    {table : alloc.vec.Vec U128} {ids} {prev inter store : U16} {stored memo} {l : U32} {r}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF p.1.t.u.levels) (legal : ScanLegal o q)
    (run : (FastScan.twinSort p idx todo (table, ids, prev, inter, store) (stored, memo) l).evalWith cc
      (FastScan.twinSort p idx todo (table, ids, prev, inter, store) (stored, memo) l).entry q = ok (r, rest)) :
    FastScan.sourceSort p.1 p.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 idx todo table ids store memo l =
      ok r ∧ ScanLegal o rest := by
  unfold FastScan.twinSort at run
  unfold FastScan.sourceSort
  obtain ⟨_, mid, read, run⟩ := bind_body_ok run
  rw [parse.level_mask_of_src levels.base legal read, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  exact ⟨done, allReplies_suffix (pre ▸ legal)⟩

private theorem FastScan.twinConst_src {cc} {p : FastLoopArgs} {e : U32} {idx : Usize} {todo : alloc.vec.Vec U32}
    {table : alloc.vec.Vec U128} {ids} {prev inter store : U16} {stored memo} {empty : Bool} {r}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.2.2.2.2.2.1.storage) (levels : ArenaWF p.1.t.u.levels) (legal : ScanLegal o q)
    (run : (FastScan.twinConst p e idx todo (table, ids, prev, inter, store) (stored, memo) empty).evalWith cc
      (FastScan.twinConst p e idx todo (table, ids, prev, inter, store) (stored, memo) empty).entry q = ok (r, rest)) :
    FastScan.sourceConst p.1 p.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 e idx todo
      table ids store memo empty = ok r ∧ ScanLegal o rest := by
  unfold FastScan.twinConst at run
  unfold FastScan.sourceConst
  obtain ⟨route, mid, work, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  by_cases isEmpty : empty = true
  · rw [ite_eq_left isEmpty]
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos isEmpty).symm.trans work)
    exact ⟨(bind_ok_of eq).trans done, legal⟩
  · rw [ite_eq_right isEmpty]
    obtain ⟨_, mid', read, work⟩ := bind_body_ok ((evalWith_dite_neg isEmpty).symm.trans work)
    rw [fast_mask_view_alt_src levels wf.packed wf.level_args legal read]
    erw [bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
    exact ⟨(bind_ok_of eq).trans done, allReplies_suffix (pre ▸ legal)⟩

private theorem FastScan.twinLet_src {cc} {p : FastLoopArgs} {todo : alloc.vec.Vec U32}
    {table : alloc.vec.Vec U128} {ids} {prev inter store : U16} {stored memo} {x y z : U32} {r}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.2.2.2.2.2.1.storage) (legal : ScanLegal o q)
    (run : (FastScan.twinLet p todo (table, ids, prev, inter, store) (stored, memo) x y z).evalWith cc
      (FastScan.twinLet p todo (table, ids, prev, inter, store) (stored, memo) x y z).entry q = ok (r, rest)) :
    FastScan.sourceLet p.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 todo table ids memo
      x y z = ok r ∧ ScanLegal o rest := by
  unfold FastScan.twinLet at run
  unfold FastScan.sourceLet
  obtain ⟨_, _, read, legal, run⟩ := scan_poly wf legal run
  rw [read, bind_ok]
  obtain ⟨_, push, run⟩ := bind_lift_ok run
  rw [push, bind_ok]
  obtain ⟨_, _, read, legal, run⟩ := scan_poly wf legal run
  rw [read, bind_ok]
  obtain ⟨_, push, run⟩ := bind_lift_ok run
  rw [push, bind_ok]
  obtain ⟨_, _, read, legal, run⟩ := scan_poly wf legal run
  rw [read, bind_ok]
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  exact ⟨done, legal⟩

private theorem FastScan.twinProj_src {cc} {p : FastLoopArgs} {todo : alloc.vec.Vec U32}
    {table : alloc.vec.Vec U128} {ids} {prev inter store : U16} {stored memo} {z : U32} {r}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.2.2.2.2.2.1.storage) (legal : ScanLegal o q)
    (run : (FastScan.twinProj p todo (table, ids, prev, inter, store) (stored, memo) z).evalWith cc
      (FastScan.twinProj p todo (table, ids, prev, inter, store) (stored, memo) z).entry q = ok (r, rest)) :
    FastScan.sourceProj p.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 todo table ids memo
      z = ok r ∧ ScanLegal o rest := by
  unfold FastScan.twinProj at run
  unfold FastScan.sourceProj
  obtain ⟨_, _, read, legal, run⟩ := scan_poly wf legal run
  rw [read, bind_ok]
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  exact ⟨done, legal⟩

private theorem FastScan.twinPair_src {cc} {p : FastLoopArgs} {todo : alloc.vec.Vec U32}
    {table : alloc.vec.Vec U128} {ids} {prev inter store : U16} {memo} {x y : U32} {r}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.2.2.2.2.2.1.storage) (legal : ScanLegal o q)
    (run : (FastScan.twinPair p todo (table, ids, prev, inter, store) (memo, x, y)).evalWith cc
      (FastScan.twinPair p todo (table, ids, prev, inter, store) (memo, x, y)).entry q = ok (r, rest)) :
    FastScan.sourcePair p.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 todo table ids
      (memo, x, y) = ok r ∧ ScanLegal o rest := by
  unfold FastScan.twinPair at run
  unfold FastScan.sourcePair
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, _, read, legal, run⟩ := scan_poly wf legal run
  rw [read, bind_ok]
  obtain ⟨_, push, run⟩ := bind_lift_ok run
  rw [push, bind_ok]
  obtain ⟨_, _, read, legal, run⟩ := scan_poly wf legal run
  rw [read, bind_ok]
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  exact ⟨done, legal⟩


private theorem FastScan.twinTail_src {cc} {p : FastLoopArgs} {todo : alloc.vec.Vec U32}
    {table : alloc.vec.Vec U128} {ids} {prev inter store : U16} {scan} {r}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.2.2.2.2.2.1.storage) (legal : ScanLegal o q)
    (run : (FastScan.twinTail p todo (table, ids, prev, inter, store) scan).evalWith cc
      (FastScan.twinTail p todo (table, ids, prev, inter, store) scan).entry q = ok (r, rest)) :
    FastScan.sourceTail p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2 todo table ids prev inter scan =
      ok r ∧ ScanLegal o rest := by
  unfold FastScan.twinTail at run
  unfold FastScan.sourceTail
  obtain ⟨route, routeEq, run⟩ := bind_lift_ok run
  rw [bind_ok_of routeEq]
  obtain ⟨pairs, mid, pair, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  cases route with
  | inl pending =>
    rcases pending with ⟨memo, x, y⟩
    dsimp only at pair ⊢
    obtain ⟨eq, legal⟩ := FastScan.twinPair_src wf legal pair
    rw [eq, bind_ok]
    exact ⟨done, legal⟩
  | inr finished =>
    dsimp only at pair ⊢
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok pair
    cases Result.ok_injective eq
    rw [bind_ok]
    exact ⟨done, legal⟩

private theorem FastScan.twinPending_src {cc} {p : FastLoopArgs} {e : U32} {idx : Usize} {prev : U16}
    {todo : alloc.vec.Vec U32} {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.2.2.2.2.2.1.storage) (levels : ArenaWF p.1.t.u.levels) (legal : ScanLegal o q)
    (run : (FastScan.twinPending p e idx prev todo).evalWith cc
      (FastScan.twinPending p e idx prev todo).entry q = ok (r, rest)) :
    FastScan.sourcePending p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2 e idx prev todo = ok r ∧ ScanLegal o rest := by
  rw [FastScan.twinPending_split] at run
  rw [FastScan.sourcePending_split]
  obtain ⟨⟨table, ids, lastPrev, lastInter, store⟩, select, run⟩ := bind_lift_ok run
  rw [select, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨⟨stored, memo⟩, replace, run⟩ := bind_lift_ok run
  rw [replace, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨node, _, read, run⟩ := bind_body_ok run
  rw [scope_backend.StorageView.view_node_src wf.packed wf.extra legal read, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨scan, _, arm, tail⟩ := MBody.evalWith_bind_ok run
  clear run
  cases node
  all_goals dsimp only at arm ⊢
  case «Sort» l =>
    obtain ⟨eq, legal⟩ := FastScan.twinSort_src levels legal arm
    rw [eq, bind_ok]
    exact FastScan.twinTail_src wf legal tail
  case Const _ empty =>
    obtain ⟨eq, legal⟩ := FastScan.twinConst_src wf levels legal arm
    rw [eq, bind_ok]
    exact FastScan.twinTail_src wf legal tail
  case Let x y z =>
    obtain ⟨eq, legal⟩ := FastScan.twinLet_src wf legal arm
    rw [eq, bind_ok]
    exact FastScan.twinTail_src wf legal tail
  case Proj _ _ z =>
    obtain ⟨eq, legal⟩ := FastScan.twinProj_src wf legal arm
    rw [eq, bind_ok]
    exact FastScan.twinTail_src wf legal tail
  all_goals
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok arm
    cases Result.ok_injective eq
    rw [bind_ok]
    exact FastScan.twinTail_src wf legal tail

private theorem FastScan.twinSome_src {cc} {p : FastLoopArgs} {a : Option U32 × alloc.vec.Vec U32} {e : U32}
    {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.2.2.2.2.2.1.storage) (levels : ArenaWF p.1.t.u.levels) (legal : ScanLegal o q)
    (run : (FastScan.twinSome p a e).evalWith cc (FastScan.twinSome p a e).entry q = ok (r, rest)) :
    FastScan.sourceSome p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2 a.2 e = ok r ∧ ScanLegal o rest := by
  rw [FastScan.twinSome_split] at run
  rw [FastScan.sourceSome_split]
  obtain ⟨idx, cast, run⟩ := bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨prev, get, run⟩ := bind_lift_ok run
  rw [get, bind_ok]
  obtain ⟨gate, gateEq, run⟩ := bind_lift_ok run
  rw [gateEq, bind_ok]
  cases gate with
  | inl todo =>
    dsimp only at run ⊢
    exact FastScan.twinPending_src wf levels legal run
  | inr next =>
    dsimp only at run ⊢
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨eq, legal⟩

private theorem FastScan.sourceSort_terms {i dm dm1 lli idx v1 v2 hm sid nm l X}
    (h : FastScan.sourceSort i dm dm1 lli idx v1 v2 hm sid nm l = ok (Sum.inr (Sum.inr X))) : X.1 = i.t := by
  unfold FastScan.sourceSort at h
  repeat' (scope_step h)
  all_goals cases Result.ok_injective h
  all_goals rfl

private theorem FastScan.sourceConst_terms {i dm sv dm1 lli e idx v1 v2 hm sid nm empty X}
    (h : FastScan.sourceConst i dm sv dm1 lli e idx v1 v2 hm sid nm empty = ok (Sum.inr (Sum.inr X))) :
    X.1 = i.t := by
  unfold FastScan.sourceConst at h
  repeat' (scope_step h)
  all_goals cases Result.ok_injective h
  all_goals rfl

private theorem FastScan.sourceLet_terms {i sv dm1 lli v1 v2 hm nm x y z X}
    (h : FastScan.sourceLet i sv dm1 lli v1 v2 hm nm x y z = ok (Sum.inr (Sum.inr X))) : X.1 = i.t := by
  unfold FastScan.sourceLet at h
  repeat' (scope_step h)
  all_goals (cases Result.ok_injective h; rfl)

private theorem FastScan.sourceProj_terms {i sv dm1 lli v1 v2 hm nm z X}
    (h : FastScan.sourceProj i sv dm1 lli v1 v2 hm nm z = ok (Sum.inr (Sum.inr X))) : X.1 = i.t := by
  unfold FastScan.sourceProj at h
  repeat' (scope_step h)
  all_goals (cases Result.ok_injective h; rfl)

private theorem FastScan.sourcePair_terms {i sv dm1 lli v1 v2 hm t r}
    (h : FastScan.sourcePair i sv dm1 lli v1 v2 hm t = ok r) :
    Sum.elim (fun x => x.1) (fun x => x.1) r = i.t := by
  unfold FastScan.sourcePair at h
  repeat' (scope_step h)
  all_goals (cases Result.ok_injective h; rfl)

private theorem FastScan.sourceTail_frame {i root dm mid flat n sv dm1 lli s v1 v2 hm lp li scan t}
    (arm : ∀ X, scan = Sum.inr (Sum.inr X) → X.1 = i.t)
    (h : FastScan.sourceTail i root dm mid flat n sv dm1 lli s v1 v2 hm lp li scan = ok (Sum.inr t)) :
    t.1.t = i.t ∧ t.2.2.2.2.2.2.1 = sv := by
  unfold FastScan.sourceTail at h
  repeat' (scope_step h FastScan.sourcePair_terms)
  all_goals cases Result.ok_injective h
  all_goals first | exact ⟨‹_›, rfl⟩ | exact ⟨arm _ rfl, rfl⟩

private theorem FastScan.sourcePending_frame {i root dm mid flat n sv lp li dm1 lli s e idx prev v1 t}
    (h : FastScan.sourcePending i root dm mid flat n sv lp li dm1 lli s e idx prev v1 = ok (Sum.inr t)) :
    t.1.t = i.t ∧ t.2.2.2.2.2.2.1 = sv := by
  rw [FastScan.sourcePending_split] at h
  obtain ⟨⟨table, ids, lastPrev, lastInter, store⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, memo⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨node, _, h⟩ := bind_eq_ok h
  obtain ⟨scan, arm, h⟩ := bind_eq_ok h
  refine FastScan.sourceTail_frame (fun X hX => ?_) h
  subst hX
  cases node
  all_goals dsimp only at arm
  case «Sort» => exact FastScan.sourceSort_terms arm
  case Const => exact FastScan.sourceConst_terms arm
  case Let => exact FastScan.sourceLet_terms arm
  case Proj => exact FastScan.sourceProj_terms arm
  all_goals cases Result.ok_injective arm
  all_goals rfl

private theorem FastScan.sourceSome_frame {i root dm mid flat n sv lp li dm1 lli s v e t}
    (h : FastScan.sourceSome i root dm mid flat n sv lp li dm1 lli s v e = ok (Sum.inr t)) :
    t.1.t = i.t ∧ t.2.2.2.2.2.2.1 = sv := by
  rw [FastScan.sourceSome_split] at h
  obtain ⟨idx, _, h⟩ := bind_eq_ok h
  obtain ⟨prev, _, h⟩ := bind_eq_ok h
  obtain ⟨gate, gateEq, h⟩ := bind_eq_ok h
  rcases gate with todo | next
  · exact FastScan.sourcePending_frame h
  · cases Result.ok_injective h
    unwind gateEq
    all_goals cases Result.ok_injective gateEq
    all_goals exact ⟨rfl, rfl⟩

private theorem params_within_fast_idle_loop_src
    {s : parse.Input} {root : U32} {mask : U128} {maskId : U16} {flat : Bool}
    {count : Usize} {sv : scope_backend.StorageView} {prev inter : U16}
    {leaf : U128} {leafId : U16} {storage : scope_backend.Storage}
    {out : parse.Input × Bool × Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF sv.storage) (levels : ArenaWF s.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop1 s root mask maskId flat count sv
      prev inter leaf leafId storage).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop1 s root mask maskId flat count sv
        prev inter leaf leafId storage).entry q = Result.ok (out, rest)) :
    s.params_within_fast_loop0_loop1 root mask maskId flat count sv prev inter leaf leafId storage =
      Result.ok out := by
  rw [FastScan.twin_split] at run
  let spec (_ : Unit) (p : FastLoopArgs) (q : Cursor pureSignature)
      (out : parse.Input × Bool × Bool) (_ : Cursor pureSignature) :=
    TermStoreWF p.2.2.2.2.2.2.1.storage → ArenaWF p.1.t.u.levels → ScanLegal o q →
      p.1.params_within_fast_loop0_loop1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2 = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (s, root, mask, maskId, flat, count, sv, prev, inter, leaf, leafId, storage) q out rest run wf levels legal
  intro _ p cc ih cursor out tail run wf levels legal
  rw [FastScan.source_split]
  obtain ⟨⟨entry, todo⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨route, mid, work, tailRun⟩ := MBody.evalWith_bind_ok run
  cases entry with
  | none =>
    dsimp only at work ⊢
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
    cases Result.ok_injective eq
    rw [bind_ok]
    dsimp only at tailRun ⊢
    exact (MBody.evalWith_lift_ok tailRun).1
  | some e =>
    dsimp only at work ⊢
    obtain ⟨step, legal⟩ := FastScan.twinSome_src wf levels legal work
    rw [step, bind_ok]
    cases route with
    | inl done =>
      dsimp only at tailRun ⊢
      exact (MBody.evalWith_lift_ok tailRun).1
    | inr next =>
      dsimp only at tailRun ⊢
      obtain ⟨terms, view⟩ := FastScan.sourceSome_frame step
      have wf' : TermStoreWF next.2.2.2.2.2.2.1.storage := view ▸ wf
      have levels' : ArenaWF next.1.t.u.levels := terms ▸ levels
      exact ih () _ _ _ _ (MBody.evalWith_call_ok tailRun) wf' levels' legal

private theorem level_param_bit_fields {s s' : parse.Input} {p : U32} {bit : Option U128}
    (call : s.level_param_bit p = Result.ok (bit, s')) :
    s'.t = s.t ∧ s'.recording_deps = s.recording_deps := by
  unfold parse.Input.level_param_bit at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

private abbrev FastOuterResult := Sum (Bool × parse.Input) parse.Input
private abbrev FastOuterArgs := Slice U32 × parse.Input × U32 × U128 × core.slice.iter.Iter U32

#decompose Leap.Host.Twin.Body.Kernel.parse.Input.params_within_fast_loop0 FastOuter.twin_split
  argArg 4 (lam 2 (argArg 7 (lam 1 (argArg 6 (argArg 3 (full)))))) => FastOuter.twinNone
  argArg 4 (lam 2 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full))))))) => FastOuter.twinSome

#decompose FastOuter.twinNone FastOuter.twinNone_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full))))))))))) => FastOuter.twinSlot
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (full)))))))) => FastOuter.twinNoneTail

#decompose FastOuter.twinSlot FastOuter.twinSlot_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (argArg 4 (lam 1 (full))))))))))) => FastOuter.twinScan

#decompose FastOuter.twinScan FastOuter.twinScan_split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))))) => FastOuter.twinIdle

#decompose parse.Input.params_within_fast_loop0 FastOuter.source_split
  letAt 1 (branch 0 (full)) => FastOuter.sourceNone
  letAt 1 (branch 1 (full)) => FastOuter.sourceSome

#decompose FastOuter.sourceNone FastOuter.sourceNone_split
  letAt 4 (branch 0 (full)) => FastOuter.sourceSlot
  letRange 4 2 => FastOuter.sourceNoneTail

#decompose FastOuter.sourceSlot FastOuter.sourceSlot_split
  letAt 5 (branch 0 (full)) => FastOuter.sourceScan

#decompose FastOuter.sourceScan FastOuter.sourceScan_split
  afterLets (branch 1 (full)) => FastOuter.sourceIdle

private theorem FastOuter.twinIdle_src {cc} {p : FastOuterArgs} {table ids} {maskId : U16} {count : Usize}
    {sm memo} {todo : alloc.vec.Vec U32} {storage : scope_backend.Storage} {view : scope_backend.StorageView}
    {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.1.t.scope) (levels : ArenaWF p.2.1.t.u.levels)
    (viewStorage : view.storage = p.2.1.t.scope) (legal : ScanLegal o q)
    (run : (FastOuter.twinIdle p (table, ids, maskId) count (sm, memo) todo storage view).evalWith cc
      (FastOuter.twinIdle p (table, ids, maskId) count (sm, memo) todo storage view).entry q = ok (r, rest)) :
    FastOuter.sourceIdle p.1 p.2.1 p.2.2.1 p.2.2.2.1 table ids maskId count sm memo todo storage view = ok r ∧
      ScanLegal o rest := by
  unfold FastOuter.twinIdle at run
  unfold FastOuter.sourceIdle
  obtain ⟨⟨scanned, accepted, overflow⟩, _, inner, run⟩ := bind_body_ok run
  have replay := params_within_fast_idle_loop_src (viewStorage.symm ▸ wf) (by exact levels) legal inner
  rw [replay, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, front⟩ := body_prefix _ _ inner
  replace legal := allReplies_suffix (front ▸ legal)
  obtain ⟨route, routeEq, run⟩ := bind_lift_ok run
  rw [routeEq, bind_ok]
  cases route with
  | inl _ =>
    dsimp only at run ⊢
    obtain ⟨_, clearEq, run⟩ := bind_lift_ok run
    rw [clearEq, bind_ok]
    by_cases over : overflow = true
    · rw [ite_eq_left over]
      obtain ⟨_, _, slow, run⟩ := bind_body_ok ((evalWith_dite_pos over).symm.trans run)
      have sameTerms : scanned.t = p.2.1.t := Layered.Check.params_within_fast_scan_terms replay
      rw [inductive.params_within_src (sameTerms.symm ▸ wf.packed.base) (sameTerms.symm ▸ wf.extra.base)
        (sameTerms.symm ▸ wf.level_args.base) (sameTerms.symm ▸ levels.base) legal slow, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ slow
      obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
      exact ⟨done, allReplies_suffix (pre ▸ legal)⟩
    · rw [ite_eq_right over]
      obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg over).symm.trans run)
      exact ⟨done, legal⟩
  | inr _ =>
    dsimp only at run ⊢
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨done, legal⟩

private theorem FastOuter.twinScan_src {cc} {p : FastOuterArgs} {table ids} {maskId : U16} {count : Usize}
    {sm memo} {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : p.2.1.recording_deps = false) (wf : TermStoreWF p.2.1.t.scope) (levels : ArenaWF p.2.1.t.u.levels)
    (legal : ScanLegal o q)
    (run : (FastOuter.twinScan p (table, ids, maskId) count (sm, memo)).evalWith cc
      (FastOuter.twinScan p (table, ids, maskId) count (sm, memo)).entry q = ok (r, rest)) :
    FastOuter.sourceScan p.1 p.2.1 p.2.2.1 p.2.2.2.1 table ids maskId count (sm, memo) = ok r ∧
      ScanLegal o rest := by
  rw [FastOuter.twinScan_split] at run
  rw [FastOuter.sourceScan_split]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, clearEq, run⟩ := bind_lift_ok run
  rw [clearEq, bind_ok]
  obtain ⟨_, pushEq, run⟩ := bind_lift_ok run
  rw [pushEq, bind_ok]
  obtain ⟨storage, deref, run⟩ := bind_lift_ok run
  rw [deref, bind_ok]
  obtain ⟨view, viewRun, run⟩ := bind_lift_ok run
  rw [viewRun, bind_ok]
  have stored : storage = p.2.1.t.scope := (Result.ok_injective deref).symm
  subst stored
  have viewStorage : view.storage = p.2.1.t.scope := by
    unfold scope_backend.Storage.unfrozen_view at viewRun
    obtain ⟨_, _, viewRun⟩ := bind_eq_ok viewRun
    obtain ⟨_, _, viewRun⟩ := bind_eq_ok viewRun
    cases Result.ok_injective viewRun
    rfl
  have notRecording : ¬p.2.1.recording_deps = true := by simp [idle]
  rw [ite_eq_right notRecording]
  exact FastOuter.twinIdle_src wf levels viewStorage legal ((evalWith_dite_neg notRecording).symm.trans run)

private theorem FastOuter.twinSlot_src {cc} {p : FastOuterArgs} {table ids} {maskId : U16}
    {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : p.2.1.recording_deps = false) (wf : TermStoreWF p.2.1.t.scope) (levels : ArenaWF p.2.1.t.u.levels)
    (legal : ScanLegal o q)
    (run : (FastOuter.twinSlot p (table, ids, maskId)).evalWith cc
      (FastOuter.twinSlot p (table, ids, maskId)).entry q = ok (r, rest)) :
    FastOuter.sourceSlot p.1 p.2.1 p.2.2.1 p.2.2.2.1 (table, ids, maskId) = ok r ∧ ScanLegal o rest := by
  rw [FastOuter.twinSlot_split] at run
  rw [FastOuter.sourceSlot_split]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, deref, run⟩ := bind_lift_ok run
  rw [deref, bind_ok]
  obtain ⟨count, len, run⟩ := bind_lift_ok run
  rw [len, bind_ok]
  obtain ⟨_, cache, run⟩ := bind_lift_ok run
  rw [cache, bind_ok]
  obtain ⟨route, routeEq, run⟩ := bind_lift_ok run
  rw [routeEq, bind_ok]
  obtain ⟨_, _, scan, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  cases route with
  | inl pending =>
    rcases pending with ⟨sm, memo⟩
    dsimp only at scan ⊢
    obtain ⟨eq, legal⟩ := FastOuter.twinScan_src idle wf levels legal scan
    rw [eq, bind_ok]
    exact ⟨done, legal⟩
  | inr _ =>
    dsimp only at scan ⊢
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok scan
    cases Result.ok_injective eq
    rw [bind_ok]
    exact ⟨done, legal⟩

private theorem FastOuter.twinNoneTail_src {cc} {p : FastOuterArgs} {slot} {r} {o : Option InputId}
    {q rest : Cursor pureSignature}
    (idle : p.2.1.recording_deps = false) (wf : TermStoreWF p.2.1.t.scope) (levels : ArenaWF p.2.1.t.u.levels)
    (legal : ScanLegal o q)
    (run : (FastOuter.twinNoneTail p slot).evalWith cc (FastOuter.twinNoneTail p slot).entry q = ok (r, rest)) :
    FastOuter.sourceNoneTail p.1 p.2.1 p.2.2.1 p.2.2.2.1 slot = ok r ∧ ScanLegal o rest := by
  unfold FastOuter.twinNoneTail at run
  unfold FastOuter.sourceNoneTail
  obtain ⟨_, _, work, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
  cases slot with
  | inl slot =>
    rcases slot with ⟨table, ids, maskId⟩
    dsimp only at work ⊢
    obtain ⟨eq, legal⟩ := FastOuter.twinSlot_src idle wf levels legal work
    rw [eq, bind_ok]
    exact ⟨done, legal⟩
  | inr _ =>
    dsimp only at work ⊢
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
    cases Result.ok_injective eq
    rw [bind_ok]
    exact ⟨done, legal⟩

private theorem FastOuter.twinNone_src {cc} {p : FastOuterArgs} {r} {o : Option InputId}
    {q rest : Cursor pureSignature}
    (idle : p.2.1.recording_deps = false) (wf : TermStoreWF p.2.1.t.scope) (levels : ArenaWF p.2.1.t.u.levels)
    (legal : ScanLegal o q)
    (run : (FastOuter.twinNone p).evalWith cc (FastOuter.twinNone p).entry q = ok (r, rest)) :
    FastOuter.sourceNone p.1 p.2.1 p.2.2.1 p.2.2.2.1 = ok r ∧ ScanLegal o rest := by
  rw [FastOuter.twinNone_split] at run
  rw [FastOuter.sourceNone_split]
  obtain ⟨_, isEmpty, run⟩ := bind_lift_ok run
  rw [isEmpty, bind_ok]
  obtain ⟨table, prepare, run⟩ := bind_lift_ok run
  rw [prepare, bind_ok]
  obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
  rw [lookup, bind_ok]
  obtain ⟨_, _, work, tail⟩ := MBody.evalWith_bind_ok run
  clear run
  cases cached with
  | none =>
    dsimp only at work ⊢
    by_cases fits : table.len < 65536#usize
    · rw [ite_eq_left fits]
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos fits).symm.trans work)
      rw [bind_ok_of eq]
      exact FastOuter.twinNoneTail_src idle wf levels legal tail
    · rw [ite_eq_right fits]
      obtain ⟨_, _, slow, work⟩ := bind_body_ok ((evalWith_dite_neg fits).symm.trans work)
      rw [inductive.params_within_src wf.packed.base wf.extra.base wf.level_args.base levels.base legal slow,
        bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ slow
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
      rw [bind_ok_of eq]
      exact FastOuter.twinNoneTail_src idle wf levels (allReplies_suffix (pre ▸ legal)) tail
  | some _ =>
    dsimp only at work ⊢
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok work
    rw [bind_ok_of eq]
    exact FastOuter.twinNoneTail_src idle wf levels legal tail

private theorem FastOuter.twinSome_src {cc} {p : FastOuterArgs} {a : Option U32 × core.slice.iter.Iter U32}
    {e : U32} {r} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF p.2.1.t.scope) (levels : ArenaWF p.2.1.t.u.levels) (legal : ScanLegal o q)
    (run : (FastOuter.twinSome p a e).evalWith cc (FastOuter.twinSome p a e).entry q = ok (r, rest)) :
    FastOuter.sourceSome p.1 p.2.1 p.2.2.1 p.2.2.2.1 a.2 e = ok r ∧ ScanLegal o rest := by
  unfold FastOuter.twinSome at run
  unfold FastOuter.sourceSome
  obtain ⟨⟨bit, s'⟩, update, run⟩ := bind_lift_ok run
  have sameTerms := (level_param_bit_fields update).1
  rw [update, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases bit with
  | none =>
    dsimp only at run ⊢
    obtain ⟨_, _, slow, run⟩ := bind_body_ok run
    rw [inductive.params_within_src (sameTerms.symm ▸ wf.packed.base) (sameTerms.symm ▸ wf.extra.base)
      (sameTerms.symm ▸ wf.level_args.base) (sameTerms.symm ▸ levels.base) legal slow, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ slow
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨done, allReplies_suffix (pre ▸ legal)⟩
  | some _ =>
    dsimp only at run ⊢
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨done, legal⟩

private theorem FastOuter.sourceNone_settles {params s root mask t}
    (h : FastOuter.sourceNone params s root mask = ok (Sum.inr (Sum.inl t))) : False := by
  rw [FastOuter.sourceNone_split] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  unfold FastOuter.sourceNoneTail at h
  obtain ⟨route, _, h⟩ := bind_eq_ok h
  cases route <;> cases Result.ok_injective h

private theorem FastOuter.sourceSome_frame {params s root mask iter e t}
    (h : FastOuter.sourceSome params s root mask iter e = ok (Sum.inr (Sum.inl t))) :
    t.1.t = s.t ∧ t.1.recording_deps = s.recording_deps := by
  unfold FastOuter.sourceSome at h
  obtain ⟨⟨bit, s'⟩, update, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases bit with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact level_param_bit_fields update

private theorem params_outer_idle_src
    {s : parse.Input} {params : Slice U32} {root : U32} {mask : U128}
    {iter : core.slice.iter.Iter U32} {out : FastOuterResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : s.recording_deps = false) (wf : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast_loop0 params s root mask iter).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast_loop0 params s root mask iter).entry q =
        Result.ok (out, rest)) :
    parse.Input.params_within_fast_loop0 params s root mask iter = Result.ok out := by
  rw [FastOuter.twin_split] at run
  let spec (_ : Unit) (p : FastOuterArgs) (q : Cursor pureSignature) (out : FastOuterResult)
      (_ : Cursor pureSignature) :=
    p.2.1.recording_deps = false → TermStoreWF p.2.1.t.scope → ArenaWF p.2.1.t.u.levels → ScanLegal o q →
      parse.Input.params_within_fast_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (params, s, root, mask, iter) q out rest run idle wf levels legal
  intro _ p cc ih cursor out tail run idle wf levels legal
  rw [FastOuter.source_split]
  obtain ⟨⟨entry, iter'⟩, next, run⟩ := bind_lift_ok run
  rw [next, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨route, _, work, tailRun⟩ := MBody.evalWith_bind_ok run
  cases entry with
  | none =>
    dsimp only at work ⊢
    obtain ⟨eq, _⟩ := FastOuter.twinNone_src idle wf levels legal work
    rw [eq, bind_ok]
    rcases route with _ | _ | _
    · dsimp only at tailRun ⊢
      exact (MBody.evalWith_lift_ok tailRun).1
    · exact (FastOuter.sourceNone_settles eq).elim
    · dsimp only at tailRun ⊢
      exact (MBody.evalWith_lift_ok tailRun).1
  | some e =>
    dsimp only at work ⊢
    obtain ⟨eq, legal⟩ := FastOuter.twinSome_src wf levels legal work
    rw [eq, bind_ok]
    rcases route with _ | next | _
    · dsimp only at tailRun ⊢
      exact (MBody.evalWith_lift_ok tailRun).1
    · dsimp only at tailRun ⊢
      obtain ⟨terms, recording⟩ := FastOuter.sourceSome_frame eq
      have idle' : next.1.recording_deps = false := recording.trans idle
      have wf' : TermStoreWF next.1.t.scope := terms ▸ wf
      have levels' : ArenaWF next.1.t.u.levels := terms ▸ levels
      exact ih () _ _ _ _ (MBody.evalWith_call_ok tailRun) idle' wf' levels' legal
    · dsimp only at tailRun ⊢
      exact (MBody.evalWith_lift_ok tailRun).1

/-- Replay the universe-scope parameter check in a session that uses the node memo. -/
theorem parse.Input.params_within_fast_idle_src
    {s : parse.Input} {root : U32} {params : Slice U32} {out : Bool × parse.Input}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : s.recording_deps = false) (terms : TermStoreWF s.t.scope)
    (levels : ArenaWF s.t.u.levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast s root params).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast s root params).entry q =
        Result.ok (out, rest)) :
    s.params_within_fast root params = Result.ok out :=
  parse.Input.params_within_fast_of_loop_src terms.packed
    (params_outer_idle_src idle terms levels) legal run

end Leap.Host.Transfer
