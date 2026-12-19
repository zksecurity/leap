module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.LevelStoreWF

/-! Transfers for the `term.Terms` level rows. `Terms::level` is a wrapper: it delegates to
`Universes::level` and then rebuilds the `Terms` record, so it is the callee's transfer plus a lifted tail. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- A returning pure run of `term::Terms::level` on a cursor of legal replies gives the source equation.
The twin is the `Universes::level` call (an embedded body) followed by one lifted record rebuild. -/
theorem term.Terms.level_src {self : term.Terms} {n : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (hw : ArenaWF self.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Terms.level self n).eval
      (Leap.Host.Twin.Body.Kernel.term.Terms.level self n).entry q = ok (r, rest)) :
    term.Terms.level self n = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.term.Terms.level at h
  unfold term.Terms.level
  obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
  have hc' : term.Universes.level self.u n = ok a :=
    Leap.Host.Transfer.term.Universes.level_src hw hfm hq hc
  rw [hc', bind_ok]
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hc
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  exact (body_lift_ok h).1

private abbrev UniverseMapFlat (self : term.Universes) :=
  ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

/-- Interning a universe preserves the arena and interner premises needed by the next insertion. -/
theorem term.Universes.level_wf {self next : term.Universes} {n : level_ast.Univ} {index : U32}
    (wf : ArenaWF self.levels) (flat : (∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries))
    (run : term.Universes.level self n = ok (index, next)) :
    ArenaWF next.levels ∧ (∀ fm, (alloc.sync.Arc.deref next.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  unfold term.Universes.level at run
  obtain ⟨⟨found, arena, hints⟩, intern, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact verified_level_store.intern_wf wf flat intern

/-- Replay the loop interning the parameter levels, including the updated universe store. -/
theorem term.Universes.param_levels_loop_src {iter : core.slice.iter.Iter U32} {self : term.Universes}
    {levels : alloc.vec.Vec U32} (wf : ArenaWF self.levels) (flat : (∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries))
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec U32 × term.Universes}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels_loop iter self levels).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels_loop iter self levels).entry q = ok (r, rest)) :
    term.Universes.param_levels_loop iter self levels = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.param_levels_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter U32 × term.Universes × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : alloc.vec.Vec U32 × term.Universes) (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.levels → UniverseMapFlat p.2.1 → AllReplies (LegalReply pureClosures own) start →
        term.Universes.param_levels_loop p.1 p.2.1 p.2.2 = ok out)
    _ ?_ () (iter, self, levels) q r rest h wf flat hq
  intro _ ⟨cursor, store, acc⟩ callCore ih start out finish run wf flat legal
  dsimp only at run wf flat ⊢
  rw [Kernel.term.Universes.param_levels_loop.eq_def]
  obtain ⟨⟨param, nextIter⟩, nextEq, run⟩ := bind_lift_ok run
  rw [nextEq, bind_ok]
  cases param with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
    obtain ⟨⟨index, nextStore⟩, afterIntern, internRun, afterLevel⟩ := bind_body_ok run
    have levelEq : term.Universes.level store (.Param p) = ok (index, nextStore) :=
      term.Universes.level_src wf flat legal internRun
    obtain ⟨nextWF, nextFlat⟩ := term.Universes.level_wf wf flat levelEq
    obtain ⟨_, internPrefix⟩ := body_prefix _ _ internRun
    obtain ⟨nextAcc, pushEq, tailRun⟩ := bind_lift_ok afterLevel
    rw [levelEq, bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    rw [pushEq, bind_ok]
    exact ih () (nextIter, nextStore, nextAcc) afterIntern out finish (MBody.evalWith_call_ok tailRun)
      nextWF nextFlat (allReplies_suffix (internPrefix ▸ legal))

/-- Replay parameter iterator construction and the loop, retaining the entire returned store. -/
theorem term.Universes.param_levels_src {self : term.Universes} {ps : Slice U32}
    (wf : ArenaWF self.levels) (flat : (∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries))
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec U32 × term.Universes}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels self ps).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels self ps).entry q = ok (r, rest)) :
    term.Universes.param_levels self ps = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.param_levels.eq_body] at h
  unfold term.Universes.param_levels
  obtain ⟨iter, iterEq, loopRun⟩ := body_bind_lift_ok h
  rw [iterEq, bind_ok]
  exact term.Universes.param_levels_loop_src wf flat hq loopRun

end Leap.Host.Transfer
