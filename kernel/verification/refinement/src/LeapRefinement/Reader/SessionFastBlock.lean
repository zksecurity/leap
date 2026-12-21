module

public import LeapRefinement.Reader.FastBlock
public import LeapRefinement.Reader.SessionIndexRollback

/-!
# Fast-Loop Nested IndexMap Rollback Lifting

Lifts `SessionIndexRollback.SessionIndexNestedWF` (preserving both `IndexRollback.NestedUndoWF`
and `SessionIndexRollback.NoDenseReplacements` on `names`, `levels`, and `exprs` for three
arbitrary independent snapshot stacks `snaps : SessionIndexSnaps`) across
`Kernel.parse.Input.fast_lines_block`.

## Scope and Non-Claims

- The main wrapper theorem `parse_input_fast_lines_block_session_index_nested_wf` requires only
  `w64 : System.Platform.numBits = 64`, `SessionIndexNestedWF s snaps`, and an actual normal
  return of `parse.Input.fast_lines_block`. It derives `Fast.Live s` from `SessionIndexNestedWF`,
  invokes `Fast.block`, applies `trace_session_index_nested_wf` to the returned `Fast.Trace` over
  the exact prepared `{ s with stream_memo := sm }` (which leaves `names`, `levels`, and `exprs`
  definitionally unchanged), and retains `Fast.Frame s t` plus all wrapper and trace evidence for
  that same `sm`.
- The direct loop helper `parse_input_fast_lines_block_loop_session_index_nested_wf` takes
  `Fast.Boundary s dense dc` at loop entry from the caller (just as `Fast.block` derives
  `Fast.Boundary` for the wrapper from `Fast.Live`, which here comes from
  `live_of_sessionIndexNestedWF`).
- All theorems and controls are normal-return / trace-level implications. This module makes no
  claims about byte provenance, concrete parser execution, termination, `SessionCoreWF`,
  `SessionArenaFlatOK`, `SessionViewsCopiesInv`, `finish_read`, checkpoint token uniqueness, or
  the enclosing reader loop.
-/

@[expose] public section

namespace LeapRefinement.Reader.SessionFastBlock

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open LeapRefinement.Reader.IndexBounds
open LeapRefinement.Reader.IndexBounds.Fast
open LeapRefinement.Reader.IndexRollback
open LeapRefinement.Reader.SessionIndexRollback

/-! ## Section 1: Core Lifting (`Published`, `One Published`, `RecordPost`, `Trace`, `block`) -/

/-- `SessionIndexNestedWF` implies `Fast.Live` (all three index maps are `Bounded`). -/
theorem live_of_sessionIndexNestedWF {s : parse.Input} {snaps : SessionIndexSnaps}
    (hwf : SessionIndexNestedWF s snaps) :
    Fast.Live s :=
  ⟨hwf.1.1, hwf.2.2.1.1, hwf.2.2.2.2.1.1⟩

/-- A single `Fast.Published` step preserves `NestedUndoWF` for an arbitrary snapshot stack
`sn`, preserves `NoDenseReplacements`, and increases `L` by `1`. -/
theorem published_nested_undo_wf (w64 : System.Platform.numBits = 64)
    {m r : parse.IndexMap}
    {sn : List (Nat × (ingest.Index → Option Std.U32))}
    (hwf : NestedUndoWF m sn) (hnr : NoDenseReplacements m)
    (pub : Fast.Published m r) :
    NestedUndoWF r sn ∧ NoDenseReplacements r ∧ L r = L m + 1 := by
  obtain ⟨room, nil, _, ⟨_, push⟩, _⟩ := pub
  obtain ⟨hwf', hL'⟩ := nested_undo_wf_push_fresh w64 hwf room (clear_of_empty nil) push
  exact ⟨hwf', no_replacements_push_fresh hnr push, hL'⟩

/-- Publishing one map via `Fast.One Fast.Published` preserves `SessionIndexNestedWF` for
the identical arbitrary three snapshot stacks and increases the total logical length by `1`. -/
theorem one_published_session_index_nested_wf (w64 : System.Platform.numBits = 64)
    {s t : parse.Input} {snaps : SessionIndexSnaps}
    (hwf : SessionIndexNestedWF s snaps)
    (h : Fast.One Fast.Published s t) :
    SessionIndexNestedWF t snaps ∧
    L t.names + L t.levels + L t.exprs = L s.names + L s.levels + L s.exprs + 1 := by
  rcases hwf with ⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩
  rcases h with ⟨pubE, hN, hL⟩ | ⟨pubL, hN, hE⟩ | ⟨pubN, hL, hE⟩
  · obtain ⟨hwfE', hnrE', hLE'⟩ := published_nested_undo_wf w64 hwfE hnrE pubE
    refine ⟨⟨hN.symm ▸ hwfN, hN.symm ▸ hnrN, hL.symm ▸ hwfL, hL.symm ▸ hnrL, hwfE', hnrE'⟩, ?_⟩
    rw [hN, hL, hLE']; omega
  · obtain ⟨hwfL', hnrL', hLL'⟩ := published_nested_undo_wf w64 hwfL hnrL pubL
    refine ⟨⟨hN.symm ▸ hwfN, hN.symm ▸ hnrN, hwfL', hnrL', hE.symm ▸ hwfE, hE.symm ▸ hnrE⟩, ?_⟩
    rw [hN, hLL', hE]; omega
  · obtain ⟨hwfN', hnrN', hLN'⟩ := published_nested_undo_wf w64 hwfN hnrN pubN
    refine ⟨⟨hwfN', hnrN', hL.symm ▸ hwfL, hL.symm ▸ hnrL, hE.symm ▸ hwfE, hE.symm ▸ hnrE⟩, ?_⟩
    rw [hLN', hL, hE]; omega

/-- `Fast.RecordPost` preserves `SessionIndexNestedWF` for the identical arbitrary snapshot
stacks on both `none` (miss) and `some _` (hit). -/
theorem record_post_session_index_nested_wf (w64 : System.Platform.numBits = 64)
    {s t : parse.Input} {snaps : SessionIndexSnaps}
    {dense : Bool} {dc dc' : parse.DecimalCounter}
    {buf buf' : String} {o : Fast.Reply}
    (hwf : SessionIndexNestedWF s snaps)
    (post : Fast.RecordPost s dense dc buf o t dc' buf') :
    SessionIndexNestedWF t snaps := by
  cases o with
  | none =>
    obtain ⟨rfl, _, _⟩ := post.2.2
    exact hwf
  | some _ =>
    exact (one_published_session_index_nested_wf w64 hwf post.2.2.1).1

/-- Structural induction on `Fast.Trace` (`miss`, `last`, `more`): preserves
`SessionIndexNestedWF` for the identical arbitrary three snapshot stacks. -/
theorem trace_session_index_nested_wf (w64 : System.Platform.numBits = 64)
    {dense deps hints : Bool}
    {s t : parse.Input} {snaps : SessionIndexSnaps}
    {buf buf' : String} {n k : Std.U64} {dc : parse.DecimalCounter}
    {bytes rest : Fast.Bytes} {done : Bool}
    (hwf : SessionIndexNestedWF s snaps)
    (tr : Fast.Trace dense deps hints s buf n dc bytes t buf' k rest done) :
    SessionIndexNestedWF t snaps := by
  revert hwf
  induction tr with
  | miss _ _ =>
    intro hwf
    exact hwf
  | last _ _ post =>
    intro hwf
    exact record_post_session_index_nested_wf w64 hwf post
  | more _ _ post _ ih =>
    intro hwf
    exact ih (record_post_session_index_nested_wf w64 hwf post)

/-- Direct loop helper for callers entering at `parse.Input.fast_lines_block_loop` with
`Fast.Boundary s dense dc`: preserves `SessionIndexNestedWF` and exposes `Fast.Trace` and
`Fast.Frame`. -/
theorem parse_input_fast_lines_block_loop_session_index_nested_wf
    (w64 : System.Platform.numBits = 64)
    {s t : parse.Input} {snaps : SessionIndexSnaps}
    {start n k : Std.U64} {hints dense deps done : Bool}
    {buf buf' : String} {dc : parse.DecimalCounter} {bytes rest : Fast.Bytes}
    (hwf : SessionIndexNestedWF s snaps)
    (b : Fast.Boundary s dense dc)
    (h : s.fast_lines_block_loop start hints buf n dense deps dc bytes =
      .ok (t, buf', k, rest, done)) :
    SessionIndexNestedWF t snaps ∧ Fast.Frame s t ∧
    Fast.Trace dense deps hints s buf n dc bytes t buf' k rest done := by
  obtain ⟨tr, _, frame⟩ := Fast.loop w64 s start hints buf n dense deps dc bytes t buf' k rest done b h
  exact ⟨trace_session_index_nested_wf w64 hwf tr, frame, tr⟩

/-- Main wrapper theorem: from `w64`, `SessionIndexNestedWF s snaps`, and the actual
`parse.Input.fast_lines_block` return (with no extra entry, freshness, counter, stack, or
termination premises), derives `SessionIndexNestedWF t snaps` for the identical arbitrary
three snapshot stacks, `Fast.Frame s t`, and retains the full `Fast.block` wrapper and
`Fast.Trace` evidence for the exact prepared `StreamMemo` `sm`. -/
theorem parse_input_fast_lines_block_session_index_nested_wf
    (w64 : System.Platform.numBits = 64)
    {s t : parse.Input} {snaps : SessionIndexSnaps}
    {bytes rest : Fast.Bytes} {n k : Std.U64} {hints done : Bool}
    {buf buf' : String}
    (hwf : SessionIndexNestedWF s snaps)
    (h : s.fast_lines_block bytes n hints buf = .ok ((rest, done), t, k, buf')) :
    SessionIndexNestedWF t snaps ∧ Fast.Frame s t ∧
    ∃ dense len dc sm,
      std.collections.hash.map.HashMap.is_empty s.exprs.sparse = .ok dense ∧
      s.exprs.len = .ok len ∧ parse.DecimalCounter.new len = .ok dc ∧
      Fast.MemoEntry s bytes sm ∧
      (parse.Input.fast_lines_block_loop { s with stream_memo := sm } n hints buf n dense
        s.recording_deps dc bytes = .ok (t, buf', k, rest, done)) ∧
      Fast.Trace dense s.recording_deps hints { s with stream_memo := sm } buf n dc bytes
        t buf' k rest done := by
  obtain ⟨_, frame, dense, len, dc, sm, guard, size, init, memo, run, tr⟩ :=
    Fast.block w64 s bytes n hints buf rest done t k buf' (live_of_sessionIndexNestedWF hwf) h
  have hwfPrep : SessionIndexNestedWF { s with stream_memo := sm } snaps := hwf
  exact ⟨trace_session_index_nested_wf w64 hwfPrep tr, frame,
    dense, len, dc, sm, guard, size, init, memo, run, tr⟩

/-! ## Section 2: Normal-Return / Trace-Level Controls -/

/-- Control 1 (immediate miss over an open nested stack of depth ≥ 2): normal-return implication
constructing `tr := Fast.Trace.miss b run` and applying `trace_session_index_nested_wf w64` to
preserve the identical nested stacks. -/
theorem control_nested_trace_miss (w64 : System.Platform.numBits = 64)
    {dense deps hints : Bool} {s : parse.Input}
    {snN snL snE : List (Nat × (ingest.Index → Option Std.U32))}
    {aN bN aL bL aE bE : Nat × (ingest.Index → Option Std.U32)}
    {buf : String} {n : Std.U64} {dc : parse.DecimalCounter} {bytes : Fast.Bytes}
    (hwf : SessionIndexNestedWF s
      ⟨snN ++ [aN, bN], snL ++ [aL, bL], snE ++ [aE, bE]⟩)
    (b : Fast.Boundary s dense dc)
    (run : s.fast_record bytes dc dense deps hints buf = .ok (none, s, dc, buf)) :
    SessionIndexNestedWF s
      ⟨snN ++ [aN, bN], snL ++ [aL, bL], snE ++ [aE, bE]⟩ ∧
    Fast.Trace dense deps hints s buf n dc bytes s buf n bytes false := by
  have tr : Fast.Trace dense deps hints s buf n dc bytes s buf n bytes false := .miss b run
  exact ⟨trace_session_index_nested_wf w64 hwf tr, tr⟩

/-- Control 2 (continuing hit followed by terminal hit over an open nested stack of depth ≥ 2):
normal-return implication deriving `RecordPost` via `Fast.record` for each step, building
`Trace.more` into `Trace.last`, preserving the identical nested stacks, advancing the wrapping
`U64` line counter twice with `done = true`, and increasing the `Nat` sum of logical lengths
(`L`, which includes `identity`) by `2`. -/
theorem control_nested_trace_more_last (w64 : System.Platform.numBits = 64)
    {dense deps hints : Bool} {s0 s1 s2 : parse.Input}
    {snN snL snE : List (Nat × (ingest.Index → Option Std.U32))}
    {aN bN aL bL aE bE : Nat × (ingest.Index → Option Std.U32)}
    {buf0 buf1 buf2 : String} {n : Std.U64} {dc0 dc1 dc2 : parse.DecimalCounter}
    {bytes0 next1 next2 : Fast.Bytes}
    (hwf : SessionIndexNestedWF s0
      ⟨snN ++ [aN, bN], snL ++ [aL, bL], snE ++ [aE, bE]⟩)
    (b0 : Fast.Boundary s0 dense dc0)
    (run1 : s0.fast_record bytes0 dc0 dense deps hints buf0 =
      .ok (some (next1, true), s1, dc1, buf1))
    (run2 : s1.fast_record next1 dc1 dense deps hints buf1 =
      .ok (some (next2, false), s2, dc2, buf2)) :
    SessionIndexNestedWF s2
      ⟨snN ++ [aN, bN], snL ++ [aL, bL], snE ++ [aE, bE]⟩ ∧
    L s2.names + L s2.levels + L s2.exprs = L s0.names + L s0.levels + L s0.exprs + 2 ∧
    Fast.Trace dense deps hints s0 buf0 n dc0 bytes0 s2 buf2
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add n 1#u64) 1#u64) next2 true := by
  have post1 := Fast.record w64 s0 bytes0 dc0 dense deps hints buf0 (some (next1, true)) s1 dc1 buf1 b0 run1
  have post2 := Fast.record w64 s1 next1 dc1 dense deps hints buf1 (some (next2, false)) s2 dc2 buf2 post1.1 run2
  have tr : Fast.Trace dense deps hints s0 buf0 n dc0 bytes0 s2 buf2
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add n 1#u64) 1#u64) next2 true :=
    .more b0 run1 post1 (.last post1.1 run2 post2)
  have h1 := one_published_session_index_nested_wf w64 hwf post1.2.2.1
  have h2 := one_published_session_index_nested_wf w64 h1.1 post2.2.2.1
  exact ⟨trace_session_index_nested_wf w64 hwf tr, by omega, tr⟩

/-- Control 3 (continuing hit followed by trailing miss over an open nested stack of depth ≥ 2):
normal-return implication deriving `RecordPost` via `Fast.record`, building `Trace.more` into
`Trace.miss`, preserving the identical nested stacks, stopping at `done = false` with
`rest = next1` after one wrapping `U64` tick, and increasing the `Nat` sum of logical lengths
(`L`, which includes `identity`) by `1`. -/
theorem control_nested_trace_more_miss (w64 : System.Platform.numBits = 64)
    {dense deps hints : Bool} {s0 s1 : parse.Input}
    {snN snL snE : List (Nat × (ingest.Index → Option Std.U32))}
    {aN bN aL bL aE bE : Nat × (ingest.Index → Option Std.U32)}
    {buf0 buf1 : String} {n : Std.U64} {dc0 dc1 : parse.DecimalCounter}
    {bytes0 next1 : Fast.Bytes}
    (hwf : SessionIndexNestedWF s0
      ⟨snN ++ [aN, bN], snL ++ [aL, bL], snE ++ [aE, bE]⟩)
    (b0 : Fast.Boundary s0 dense dc0)
    (run1 : s0.fast_record bytes0 dc0 dense deps hints buf0 =
      .ok (some (next1, true), s1, dc1, buf1))
    (run2 : s1.fast_record next1 dc1 dense deps hints buf1 =
      .ok (none, s1, dc1, buf1)) :
    SessionIndexNestedWF s1
      ⟨snN ++ [aN, bN], snL ++ [aL, bL], snE ++ [aE, bE]⟩ ∧
    L s1.names + L s1.levels + L s1.exprs = L s0.names + L s0.levels + L s0.exprs + 1 ∧
    Fast.Trace dense deps hints s0 buf0 n dc0 bytes0 s1 buf1
      (core.num.U64.wrapping_add n 1#u64) next1 false := by
  have post1 := Fast.record w64 s0 bytes0 dc0 dense deps hints buf0 (some (next1, true)) s1 dc1 buf1 b0 run1
  have tr : Fast.Trace dense deps hints s0 buf0 n dc0 bytes0 s1 buf1
      (core.num.U64.wrapping_add n 1#u64) next1 false :=
    .more b0 run1 post1 (.miss post1.1 run2)
  have h1 := one_published_session_index_nested_wf w64 hwf post1.2.2.1
  exact ⟨trace_session_index_nested_wf w64 hwf tr, h1.2, tr⟩

/-- Control 4 (nested transaction chain across `fast_lines_block`):
normal-return implication chaining two nested `checkpoint_after_flush` calls (`cp1`, `cp2`),
`fast_lines_block`, inner `commit_checkpoint cp2`, and outer `rollback cp1`, proving that
`SessionIndexNestedWF` holds through the fast block on the depth-`+2` nested stack and outer
rollback restores exact `L` and `logicalGet` on all three index maps to `s0` (without claiming
existence of these returns, byte provenance, token uniqueness, or whole-session preservation). -/
theorem control_nested_checkpoint_fast_block_commit_rollback_chain
    (w64 : System.Platform.numBits = 64)
    {s0 s1 s2 s3 s4 s5 : parse.Input} {snaps0 : SessionIndexSnaps}
    {owner1 owner2 : Option Std.U64} {cp1 cp2 : parse.transaction.Checkpoint}
    {bytes rest : Fast.Bytes} {n k : Std.U64} {hints done : Bool} {buf buf' : String}
    (hwf0 : SessionIndexNestedWF s0 snaps0)
    (hcp1 : parse.transaction.Input.checkpoint_after_flush s0 owner1 = .ok (.Ok cp1, s1))
    (hcp2 : parse.transaction.Input.checkpoint_after_flush s1 owner2 = .ok (.Ok cp2, s2))
    (hfb : s2.fast_lines_block bytes n hints buf = .ok ((rest, done), s3, k, buf'))
    (hcom : parse.transaction.Input.commit_checkpoint s3 cp2 = .ok (.Ok (), s4))
    (hrb : parse.transaction.Input.rollback s4 cp1 = .ok (.Ok (), s5)) :
    SessionIndexNestedWF s3
      ⟨snaps0.names ++ [(L s0.names, logicalGet s0.names), (L s1.names, logicalGet s1.names)],
       snaps0.levels ++ [(L s0.levels, logicalGet s0.levels), (L s1.levels, logicalGet s1.levels)],
       snaps0.exprs ++ [(L s0.exprs, logicalGet s0.exprs), (L s1.exprs, logicalGet s1.exprs)]⟩ ∧
    SessionIndexNestedWF s5 snaps0 ∧
    L s5.names = L s0.names ∧ logicalGet s5.names = logicalGet s0.names ∧
    L s5.levels = L s0.levels ∧ logicalGet s5.levels = logicalGet s0.levels ∧
    L s5.exprs = L s0.exprs ∧ logicalGet s5.exprs = logicalGet s0.exprs := by
  have hwf1 := (parse_transaction_checkpoint_after_flush_index_nested_wf hwf0 hcp1).1 cp1 rfl
  have hwf2 := (parse_transaction_checkpoint_after_flush_index_nested_wf hwf1 hcp2).1 cp2 rfl
  have hwf3 := (parse_input_fast_lines_block_session_index_nested_wf w64 hwf2 hfb).1
  have hwf4 := (parse_transaction_commit_checkpoint_index_nested_wf hwf3 hcom).1 rfl
  obtain ⟨hwf5, hLN, hlogN, hLL, hlogL, hLE, hlogE⟩ :=
    (parse_transaction_rollback_index_nested_wf w64 hwf4.1 hrb).1 rfl
  have hwf3' : SessionIndexNestedWF s3
      ⟨snaps0.names ++ [(L s0.names, logicalGet s0.names), (L s1.names, logicalGet s1.names)],
       snaps0.levels ++ [(L s0.levels, logicalGet s0.levels), (L s1.levels, logicalGet s1.levels)],
       snaps0.exprs ++ [(L s0.exprs, logicalGet s0.exprs), (L s1.exprs, logicalGet s1.exprs)]⟩ := by
    simpa only [List.append_assoc, List.singleton_append] using hwf3
  exact ⟨hwf3', hwf5, hLN, hlogN, hLL, hlogL, hLE, hlogE⟩

end LeapRefinement.Reader.SessionFastBlock
