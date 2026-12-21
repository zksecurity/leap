module

public import LeapRefinement.Reader.FastLoop

/-! # Index bounds across a fast block -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Fast

open Aeneas Aeneas.Std Kernel Counter Leap.Refinement.Fixpoint

/-- Dependency recording prepares the memo at the exact word index computed
from the block and the packed arena. The loop starts with this returned memo. -/
def MemoEntry (s : parse.Input) (bytes : Bytes) (sm : parse.StreamMemo) : Prop :=
  if s.recording_deps then
    ∃ (q : Std.Usize) (storage : scope_backend.Storage) (nodes : Std.Usize),
      Slice.len bytes / 16#usize = Result.ok q ∧
      term.Terms.Insts.CoreOpsDerefDerefStorage.deref s.t = .ok storage ∧
      scope_backend.Storage.node_len storage = .ok nodes ∧
      let extra := Std.Usize.wrapping_add q 1#usize
      let need := Std.UScalar.wrapping_shr_IScalar (Std.Usize.wrapping_add nodes extra) 6#i32
      if need ≥ alloc.vec.Vec.len s.stream_memo.deps_ok then
        parse.StreamMemo.grow_deps_ok s.stream_memo need = .ok sm
      else sm = s.stream_memo
  else sm = s.stream_memo

/-- The wrapper derives the initial sparse flag and counter, then returns
the loop's actual state, line number, remainder, completion flag and scratch. -/
theorem block :
  System.Platform.numBits = 64 →
  ∀ (s : parse.Input) bytes n hints buf rest done t k buf',
    Live s → s.fast_lines_block bytes n hints buf = .ok ((rest, done), t, k, buf') →
    Live t ∧ Frame s t ∧
    ∃ dense len dc sm,
      std.collections.hash.map.HashMap.is_empty s.exprs.sparse = .ok dense ∧
      s.exprs.len = .ok len ∧ parse.DecimalCounter.new len = .ok dc ∧
      MemoEntry s bytes sm ∧
      (parse.Input.fast_lines_block_loop { s with stream_memo := sm } n hints buf n dense
        s.recording_deps dc bytes = .ok (t, buf', k, rest, done)) ∧
      Trace dense s.recording_deps hints { s with stream_memo := sm } buf n dc bytes
        t buf' k rest done := by
  intro w s bytes n hints buf rest done t k buf' live h
  rw [parse.Input.fast_lines_block] at h
  obtain ⟨dense, guard, h⟩ := bind_eq_ok h
  obtain ⟨len, size, h⟩ := bind_eq_ok h
  obtain ⟨dc, init, h⟩ := bind_eq_ok h
  obtain ⟨sm, prep, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have flag : dense = s.exprs.sparse.contents.entries.isEmpty := by
    rw [Leap.Refinement.Models.hashMap_is_empty_spec] at guard
    exact (Result.ok_injective guard).symm
  have b : Boundary {s with stream_memo := sm} dense dc :=
    ⟨live, flag, init_counts live.2.2 size init⟩
  obtain ⟨trace, post, frame⟩ := loop w _ _ _ _ _ _ _ _ _ _ _ _ _ _ b run
  refine ⟨post, frame, dense, len, dc, sm, guard, size, init, ?_, run, trace⟩
  rw [MemoEntry]
  split <;> rename_i rec
  · rw [ite_eq_left rec] at prep
    obtain ⟨q, div, prep⟩ := bind_eq_ok prep
    simp only [lift, Std.bind_ok] at prep
    obtain ⟨storage, deref, prep⟩ := bind_eq_ok prep
    obtain ⟨nodes, count, prep⟩ := bind_eq_ok prep
    refine ⟨q, storage, nodes, div, deref, count, ?_⟩
    dsimp only
    split <;> rename_i needed
    · rwa [ite_eq_left needed] at prep
    · rw [ite_eq_right needed] at prep
      exact (Result.ok_injective prep).symm
  · rw [ite_eq_right rec] at prep
    exact (Result.ok_injective prep).symm

end LeapRefinement.Reader.IndexBounds.Fast
