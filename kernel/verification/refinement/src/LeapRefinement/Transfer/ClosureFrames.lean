module

public import Kernel.Funs
public import LeapRefinement.Fixpoint

public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

/-- The parameter predicate returns the same captured store and parameter slice. -/
theorem inductive.params_within.closure.closure'.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut_capture_eq
    {c c' : inductive.params_within.closure.closure'} {arg : U32} {r : Bool}
    (run : inductive.params_within.closure.closure'.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
      c arg = ok (r, c')) : c' = c := by
  unfold Kernel.inductive.params_within.closure.closure'.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut at run
  cases c
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

theorem nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut_capture_eq
    {c c' : nbe.Engine.check_constant.closure} {arg : U32} {r : Bool}
    (run : Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut
      c arg = ok (r, c')) : c' = c := by
  unfold Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut at run
  cases c
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

theorem nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut_capture_eq
    {c c' : nbe.Engine.check_constant.closure_1} {arg : U32} {r : Bool}
    (run : Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut
      c arg = ok (r, c')) : c' = c := by
  unfold Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut at run
  cases c
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

theorem inductive.Nested.replace_uncached.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut_capture_eq
    {c c' : inductive.Nested.replace_uncached.closure_1} {arg : U32} {r : Bool}
    (run : Kernel.inductive.Nested.replace_uncached.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
      c arg = ok (r, c')) : c' = c := by
  unfold Kernel.inductive.Nested.replace_uncached.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

theorem inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool.call_mut_capture_eq
    {c c' : inductive.Nested.replace_uncached.closure_2} {arg : U32 × U32} {r : Bool}
    (run : Kernel.inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool.call_mut
      c arg = ok (r, c')) : c' = c := by
  unfold Kernel.inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool.call_mut at run
  cases c
  cases arg
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

theorem inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut_capture_eq
    {c c' : inductive.verify_rec.closure_1} {arg : env.Rule} {r : Bool}
    (run : Kernel.inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut
      c arg = ok (r, c')) : c' = c := by
  unfold Kernel.inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut at run
  cases c
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

end Leap.Host.Transfer
