import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# `take_while` at `HintIndex::candidates`

The kernel's one extracted `take_while` runs over `chunks_exact(2)` of a hint bucket
(`HintIndex.candidates`, `IteratorChunksExact U32`). Before its repair, `StdModel.takeWhileNext` also set
the flag when the source returned `none`; Rust (`self.iter.next()?`) leaves the flag to the predicate and
polls the source again on the next call. An exhausted `ChunksExact` answers that poll with `none` and keeps
its state, so at this source the two models agree on every observation: the results of every finite prefix
of `next` calls, and every predicate call with its arguments, state threading and failure, whatever the
predicate is.
-/

open Aeneas Aeneas.Std Result Kernel

namespace TakeWhileSite

/-- `StdModel.takeWhileNext` before the repair: it set the flag when the source returned `none`. -/
def oldNext {I P T : Type} (it : core.iter.traits.iterator.Iterator I T) (p : core.ops.function.FnMut P T Bool)
    (self : core.iter.adapters.take_while.TakeWhile I P) :
    Result (Option T × core.iter.adapters.take_while.TakeWhile I P) := do
  if self.flag then .ok (none, self)
  else
    let (item, iter) ← it.next self.source
    match item with
    | none => .ok (none, { self with source := iter, flag := true })
    | some x =>
      let (keep, predicate) ← p.call_mut self.predicate x
      if keep then .ok (some x, ⟨iter, false, predicate⟩)
      else .ok (none, ⟨iter, true, predicate⟩)

/-- The source at the site. -/
abbrev Src := core.slice.iter.ChunksExact U32

abbrev TW (P : Type) := core.iter.adapters.take_while.TakeWhile Src P

/-- An exhausted `ChunksExact` answers a poll with `none` and keeps its state: Rust's polls after the
first `none` are unobservable here. -/
theorem exhausted_poll (c : Src) (h : c.chunks = []) :
    (core.iter.traits.iterator.IteratorChunksExact U32).next c = ok (none, c) := by
  rcases c with ⟨chunks, remainder⟩
  simp only at h
  subst h
  rfl

/-- Old and corrected states of one run: equal, or differing only in a flag the old model set over an
exhausted source. -/
def Related {P : Type} (o n : TW P) : Prop :=
  o = n ∨ (o.flag = true ∧ n.flag = false ∧ o.source = n.source ∧ o.predicate = n.predicate ∧ n.source.chunks = [])

/-- `k` calls of `next`, continued with their results and the final state. -/
def pullK {I T β : Type} (next : I → Result (Option T × I)) : Nat → I → (List (Option T) → I → Result β) → Result β
  | 0, s, g => g [] s
  | k + 1, s, g => do
    let r ← next s
    pullK next k r.2 (fun xs s' => g (r.1 :: xs) s')

section Steps
variable {P : Type} (p : core.ops.function.FnMut P (Slice U32) Bool)

local notation "chunks" => core.iter.traits.iterator.IteratorChunksExact U32

theorem old_flagged (i : Src) (q : P) : oldNext chunks p ⟨i, true, q⟩ = ok (none, ⟨i, true, q⟩) := by
  simp [oldNext]

theorem new_flagged (i : Src) (q : P) :
    StdModel.takeWhileNext chunks p ⟨i, true, q⟩ = ok (none, ⟨i, true, q⟩) := by
  simp [StdModel.takeWhileNext]

theorem old_exhausted (rem : Slice U32) (q : P) :
    oldNext chunks p ⟨⟨[], rem⟩, false, q⟩ = ok (none, ⟨⟨[], rem⟩, true, q⟩) := by
  simp [oldNext, core.slice.iter.IteratorChunksExact.next]

theorem new_exhausted (rem : Slice U32) (q : P) :
    StdModel.takeWhileNext chunks p ⟨⟨[], rem⟩, false, q⟩ = ok (none, ⟨⟨[], rem⟩, false, q⟩) := by
  simp [StdModel.takeWhileNext, core.slice.iter.IteratorChunksExact.next]

theorem old_new_chunk (c : Slice U32) (cs : List (Slice U32)) (rem : Slice U32) (q : P) :
    oldNext chunks p ⟨⟨c :: cs, rem⟩, false, q⟩ = StdModel.takeWhileNext chunks p ⟨⟨c :: cs, rem⟩, false, q⟩ := by
  simp [oldNext, StdModel.takeWhileNext, core.slice.iter.IteratorChunksExact.next]

end Steps

/-- At the site, the old and the corrected model agree on every finite prefix of `next` results and on the
predicate's state after it, under any continuation `g`. The predicate is arbitrary, so its calls, their
arguments and their failures are part of what agrees. -/
theorem prefixes {P β : Type} (p : core.ops.function.FnMut P (Slice U32) Bool) :
    ∀ (k : Nat) (g : List (Option (Slice U32)) → P → Result β) (o n : TW P), Related o n →
      pullK (oldNext (core.iter.traits.iterator.IteratorChunksExact U32) p) k o (fun xs s => g xs s.predicate) =
      pullK (StdModel.takeWhileNext (core.iter.traits.iterator.IteratorChunksExact U32) p) k n
        (fun xs s => g xs s.predicate) := by
  intro k
  induction k with
  | zero =>
    intro g o n h
    rcases h with rfl | ⟨-, -, -, hp, -⟩
    · rfl
    · simp [pullK, hp]
  | succ k ih =>
    intro g o n h
    rcases h with rfl | ⟨ho, hn, hi, hp, hc⟩
    · rcases o with ⟨⟨cs, rem⟩, flag, q⟩
      cases flag with
      | true =>
        simp [pullK, old_flagged, new_flagged]
        exact ih (fun xs q' => g (none :: xs) q') ⟨⟨cs, rem⟩, true, q⟩ ⟨⟨cs, rem⟩, true, q⟩ (Or.inl rfl)
      | false =>
        cases cs with
        | nil =>
          simp [pullK, old_exhausted, new_exhausted]
          exact ih (fun xs q' => g (none :: xs) q') ⟨⟨[], rem⟩, true, q⟩ ⟨⟨[], rem⟩, false, q⟩
            (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
        | cons c cs =>
          simp only [pullK, old_new_chunk]
          congr 1
          funext r
          exact ih (fun xs q' => g (r.1 :: xs) q') r.2 r.2 (Or.inl rfl)
    · rcases o with ⟨oi, oflag, oq⟩
      rcases n with ⟨⟨nc, nrem⟩, nflag, nq⟩
      simp only at ho hn hi hp hc
      subst ho hn hi hp hc
      simp [pullK, old_flagged, new_exhausted]
      exact ih (fun xs q' => g (none :: xs) q') ⟨⟨[], nrem⟩, true, oq⟩ ⟨⟨[], nrem⟩, false, oq⟩
        (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- The site's run from the adapter `take_while.default` builds: identical observations for every number
of `next` calls. -/
theorem site {P : Type} (p : core.ops.function.FnMut P (Slice U32) Bool) (src : Src) (pred : P) (k : Nat) :
    pullK (oldNext (core.iter.traits.iterator.IteratorChunksExact U32) p) k ⟨src, false, pred⟩
        (fun xs s => ok (xs, s.predicate)) =
      pullK (StdModel.takeWhileNext (core.iter.traits.iterator.IteratorChunksExact U32) p) k ⟨src, false, pred⟩
        (fun xs s => ok (xs, s.predicate)) :=
  prefixes p k (fun xs q => ok (xs, q)) _ _ (Or.inl rfl)

/-- The corrected model is the one the generated `next` of the site's adapter runs. -/
example {P : Type} (p : core.ops.function.FnMut P (Slice U32) Bool) :
    core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorChunksExact U32) p =
    StdModel.takeWhileNext (core.iter.traits.iterator.IteratorChunksExact U32) p := rfl

end TakeWhileSite
