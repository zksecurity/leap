module

public import LeapRefinement.Host.Accessors
public import Aeneas.Std.Alloc.Vec.IntoIter
import all Aeneas.Std.Alloc.Vec.IntoIter

/-! Transfers for `parse` sources (section 2), in a file of their own: prover 1e owns `Parse.lean`.
`Input::clique_complete` reads the names arena once through `Arena::index`; its error-message tail is
site-free. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Input::clique_complete` on a cursor of legal replies gives the source equation. -/
theorem parse.Input.clique_complete_src {self : parse.Input} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.clique_complete self).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.clique_complete self).entry q = ok (r, rest)) :
    parse.Input.clique_complete self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.clique_complete.eq_body] at h
  unfold parse.Input.clique_complete
  generalize hcl : self.clique = cl at h ⊢
  cases cl with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some clique =>
    dsimp only at h ⊢
    obtain ⟨next, c1, h⟩ := body_bind_lift_ok h
    rw [c1, bind_ok]
    obtain ⟨a, c2, h⟩ := body_bind_lift_ok h
    rw [c2, bind_ok]
    have hnames : a = self.env.names := by
      unfold env.Environment.impl.names at c2
      exact (Result.ok_injective c2).symm
    subst hnames
    obtain ⟨i1, c3, h⟩ := body_bind_lift_ok h
    rw [c3, bind_ok]
    obtain ⟨args, mid, hidx, h⟩ := body_bind_ok h
    have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names i1 = ok args :=
      arena_index_transfer .ArcStr hw.base hq hidx
    rw [hidx', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of the `ns_lex_order` sort-key closure on a cursor of legal replies gives the source
equation: three lifts, one `Arena::index` of the names arena (which is the closure's own capture), and a site-free
tail. -/
theorem
    parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut_src
    {c : parse.ns_lex_order.closure} {args : Usize × parse.Job} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : (U64 × Str × Usize) × parse.ns_lex_order.closure}
    (hw : ArenaWF c)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut c args).eval
      (Leap.Host.Twin.Body.Kernel.parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut c args).entry q =
      ok (r, rest)) :
    parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut.eq_body] at h
  unfold parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut
  obtain ⟨i, job⟩ := args
  change (do
    let c1 ← lift (alloc.sync.Arc.deref job.context)
    let d ← lift (alloc.sync.Arc.deref job.decl)
    let i1 ← lift (UScalar.cast .Usize d.name)
    let a ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c i1
    let s ← lift (alloc.sync.Arc.as_ref a)
    let s1 ← parse.ns_key s
    ok ((c1.generation, s1, i), c)) = ok r
  obtain ⟨a, c1, h⟩ := body_bind_lift_ok h
  rw [c1, bind_ok]
  obtain ⟨a1, c2, h⟩ := body_bind_lift_ok h
  rw [c2, bind_ok]
  obtain ⟨a2, c3, h⟩ := body_bind_lift_ok h
  rw [c3, bind_ok]
  obtain ⟨a3, mid, hidx, h⟩ := body_bind_ok h
  have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c a2 = ok a3 :=
    arena_index_transfer .ArcStr hw.base hq hidx
  rw [hidx', bind_ok]
  exact (body_lift_ok h).1

/-- The `ns_lex_order` iterator: jobs enumerated, each mapped by the sort-key closure. -/
abbrev NsLexIter :=
  core.iter.adapters.map.Map (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter parse.Job))
    parse.ns_lex_order.closure

abbrev NsLexState := NsLexIter × List (U64 × Str × Usize)

noncomputable abbrev NsLexClosureInst :=
  parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize

noncomputable abbrev NsLexIterInst : core.iter.traits.iterator.Iterator NsLexIter (U64 × Str × Usize) :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter parse.Job))
    NsLexClosureInst

/-- The sort-key closure returns its own capture, so the map adapter keeps the arena it reads. -/
theorem nsLexOrderClosureFrame {c : parse.ns_lex_order.closure} {args : Usize × parse.Job}
    {r : (U64 × Str × Usize) × parse.ns_lex_order.closure}
    (run : NsLexClosureInst.call_mut c args = ok r) :
    c = r.2 := by
  obtain ⟨i, job⟩ := args
  unfold NsLexClosureInst at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  exact (Prod.mk.inj (Result.ok_injective run)).2

/-- A returning pure run of the `ns_lex_order` collect loop on a cursor of legal replies gives the source
equation: each round enumerates the next job, runs the sort-key closure on it and recurses on the pushed
accumulator, until the iterator is exhausted and the accumulator is reversed. -/
theorem alloc.vec.FromIteratorVec.iterToList.ns_lex_order_src {it : NsLexIter}
    {acc : List (U64 × Str × Usize)}
    (hw : ArenaWF it.f)
    {own : Option InputId} {q rest : Cursor pureSignature} {out : List (U64 × Str × Usize)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.Prod_U64_Str_Usize_Map_Enumerate_Iter_Job_ns_lex_order_closure_iteratorInst_Blanket_IteratorEnumerate_IteratorSliceIter
        it acc).eval
      (Leap.Host.Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.Prod_U64_Str_Usize_Map_Enumerate_Iter_Job_ns_lex_order_closure_iteratorInst_Blanket_IteratorEnumerate_IteratorSliceIter
        it acc).entry q = ok (out, rest)) :
    alloc.vec.FromIteratorVec.iterToList NsLexIterInst it acc = ok out := by
  rw [Leap.Host.Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.Prod_U64_Str_Usize_Map_Enumerate_Iter_Job_ns_lex_order_closure_iteratorInst_Blanket_IteratorEnumerate_IteratorSliceIter.eq_body]
    at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : NsLexState) (start : Cursor pureSignature)
        (out : List (U64 × Str × Usize)) (_ : Cursor pureSignature) =>
      ArenaWF p.1.f → AllReplies (LegalReply pureClosures own) start →
        alloc.vec.FromIteratorVec.iterToList NsLexIterInst p.1 p.2 = ok out)
    _ ?_ () (it, acc) q out rest h hw hq
  intro _ ⟨iter, via⟩ callCore ih start out finish run wf legal
  dsimp only at run wf ⊢
  rw [alloc.vec.FromIteratorVec.iterToList]
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, StdModel.mapIterator,
    StdModel.mapNext]
  obtain ⟨a, midOuter, runInner, runOuter⟩ := MBody.evalWith_bind_ok run
  obtain ⟨aVal, henum, runInner⟩ := bind_lift_ok runInner
  obtain ⟨opt, nextIter⟩ := aVal
  cases opt with
  | none =>
    dsimp only at runInner runOuter
    obtain ⟨haLift, _⟩ := MBody.evalWith_lift_ok runInner
    have ha : a = (none, { iter := nextIter, f := iter.f }) := (Result.ok_injective haLift).symm
    rw [ha] at runOuter
    dsimp only at runOuter
    rw [henum]
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    exact (MBody.evalWith_lift_ok runOuter).1
  | some item =>
    dsimp only at runInner runOuter
    obtain ⟨paid, afterCall, callRun, runInner⟩ := bind_body_ok runInner
    have hcall : NsLexClosureInst.call_mut iter.f item = ok paid :=
      parse.ns_lex_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0JobTupleU64Shared1StrUsize.call_mut_src
        wf legal callRun
    have frame : iter.f = paid.2 := nsLexOrderClosureFrame hcall
    obtain ⟨y, nextF⟩ := paid
    dsimp only at frame hcall runInner runOuter
    obtain ⟨haLift, hcur⟩ := MBody.evalWith_lift_ok runInner
    have ha : a = (some y, { iter := nextIter, f := nextF }) := (Result.ok_injective haLift).symm
    rw [ha, hcur] at runOuter
    dsimp only at runOuter
    rw [henum]
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    rw [hcall]
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨_, callPrefix⟩ := body_prefix _ _ callRun
    exact ih () ({ iter := nextIter, f := nextF }, y :: via) afterCall out finish
      (MBody.evalWith_call_ok runOuter) (frame ▸ wf) (allReplies_suffix (callPrefix ▸ legal))

/-- A returning pure run of `parse::ns_lex_order` on a cursor of legal replies gives the source equation: the
names arena and the job slice feed an enumerated `map` adapter, whose collect loop applies the sort-key closure
to every job; the sort and the second collect are site-free. -/
theorem parse.ns_lex_order_src {jobs : Slice parse.Job} {env1 : env.Environment}
    (hw : ArenaWF env1.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.ns_lex_order jobs env1).eval
      (Leap.Host.Twin.Body.Kernel.parse.ns_lex_order jobs env1).entry q = ok (r, rest)) :
    parse.ns_lex_order jobs env1 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.ns_lex_order.eq_body] at h
  unfold parse.ns_lex_order
  simp only [core.iter.traits.iterator.Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok]
  obtain ⟨names, hnames, run⟩ := body_bind_lift_ok h
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  obtain ⟨enumIter, henum, run⟩ := body_bind_lift_ok run
  obtain ⟨m, hmap, run⟩ := body_bind_lift_ok run
  obtain ⟨mInner, afterFill, innerRun, tailRun⟩ := body_bind_ok run
  obtain ⟨mTwo, hmIdentity, filledRun0⟩ := body_bind_lift_ok innerRun
  cases Result.ok_injective hmIdentity
  obtain ⟨keyed, afterCall, callRun, filledRun⟩ := body_bind_ok filledRun0
  obtain ⟨hvec, _⟩ := body_lift_ok filledRun
  have hnamesEq : names = env1.names := by
    unfold env.Environment.impl.names at hnames
    exact (Result.ok_injective hnames).symm
  cases Result.ok_injective hmap
  have hmf : ({ iter := enumIter, f := names } : NsLexIter).f = names := rfl
  have hkeys : alloc.vec.FromIteratorVec.iterToList NsLexIterInst { iter := enumIter, f := names } [] =
      ok keyed :=
    alloc.vec.FromIteratorVec.iterToList.ns_lex_order_src (hmf ▸ hnamesEq ▸ hw) hq callRun
  have htail := (body_lift_ok tailRun).1
  simp only [core.iter.traits.iterator.Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, core.iter.traits.iterator.Iterator.map.default,
    bind_ok] at htail
  simp only [core.iter.traits.iterator.Iterator.map.default,
    hnames, hiter, henum, hkeys, hvec, bind_ok]
  exact htail

end Leap.Host.Transfer

end
