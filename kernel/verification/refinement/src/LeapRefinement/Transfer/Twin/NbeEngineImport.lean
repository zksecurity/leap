module

public import LeapRefinement.Transfer.Twin.NbeViewImpl
public import LeapRefinement.Transfer.Twin.TermLevels

/-! Source replay for importing universes and caching a constant's imported levels. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer)

namespace Leap.Host.Transfer

private abbrev ImportMapFlat (self : nbe.Engine) :=
  ∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private theorem importLevelTailWF {engine next : nbe.Engine} {store : term.Universes}
    {key : U64} {level index result : U32}
    (h : (do
      let offset ← lift (UScalar.cast .Usize level)
      let limit ← verified_arena.Arena.base_len engine.t.u.levels
      if offset < limit then
        let imported ← table.Table.insert core.marker.CopyU32 core.default.DefaultU32 engine.s.imported key index
        ok (index, { engine with s := { engine.s with u := store, imported } })
      else ok (index, { engine with s := { engine.s with u := store } })) = ok (result, next)) :
    next.t = engine.t ∧ next.s.u = store := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl⟩

private theorem importLevelReplay {self : nbe.Engine} {l : U32}
    (sourceWF : ArenaWF self.t.u.levels) (targetWF : ArenaWF self.s.u.levels) (flat : ImportMapFlat self)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level self l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level self l).entry q = ok (r, rest)) :
    nbe.Engine.import_level self l = ok r ∧ r.2.t = self.t ∧ ArenaWF r.2.s.u.levels ∧ ImportMapFlat r.2 := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (ArenaWF self.t.u.levels → ArenaWF self.s.u.levels → ImportMapFlat self →
        AllReplies (LegalReply pureClosures own) q →
        nbe.Engine.import_level self l = ok r ∧ r.2.t = self.t ∧ ArenaWF r.2.s.u.levels ∧ ImportMapFlat r.2) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : nbe.Engine × U32)
        (start : Cursor pureSignature) (out : U32 × nbe.Engine) (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (ArenaWF p.1.t.u.levels → ArenaWF p.1.s.u.levels → ImportMapFlat p.1 →
            AllReplies (LegalReply pureClosures own) start →
            nbe.Engine.import_level p.1 p.2 = ok out ∧ out.2.t = p.1.t ∧
              ArenaWF out.2.s.u.levels ∧ ImportMapFlat out.2))
      _ ?_ () (self, l) q r rest h
    intro _ ⟨engine, level⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro sourceOK targetOK flatOK legal
    dsimp only at run sourceOK targetOK flatOK ⊢
    rw [Kernel.nbe.Engine.import_level.eq_def]
    obtain ⟨key, keyEq, run⟩ := bind_lift_ok run
    obtain ⟨entry, entryEq, run⟩ := bind_lift_ok run
    rw [keyEq, bind_ok, entryEq, bind_ok]
    cases entry with
    | some index =>
      have done := (MBody.evalWith_lift_ok run).1
      refine ⟨done, ?_⟩
      cases Result.ok_injective done
      exact ⟨rfl, targetOK, flatOK⟩
    | none =>
      dsimp only at run ⊢
      obtain ⟨offset, offsetEq, run⟩ := bind_lift_ok run
      obtain ⟨node, afterRead, nodeRun, afterNode⟩ := bind_body_ok run
      have nodeEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          level_ast.Univ.Insts.Leap_kernelStoragePageRecord engine.t.u.levels offset = ok node :=
        arena_index_transfer .Univ sourceOK.base legal nodeRun
      obtain ⟨_, readPrefix⟩ := body_prefix _ _ nodeRun
      have legalRead := allReplies_suffix (readPrefix ▸ legal)
      rw [offsetEq, bind_ok, nodeEq, bind_ok]
      obtain ⟨⟨midEngine, midNode⟩, afterBuild, buildRun, afterRebuild⟩ := MBody.evalWith_bind_ok afterNode
      obtain ⟨_, buildPrefix⟩ := member_prefix consumed _ _ buildRun
      have legalBuild := allReplies_suffix (buildPrefix ▸ legalRead)
      have rebuilt : (match (generalizing := false) node with
          | .Zero => ok (engine, .Zero)
          | .Param _ => ok (engine, node)
          | .Succ child => do
            let (id, mid) ← nbe.Engine.import_level engine child
            ok (mid, .Succ id)
          | .Max left right => do
            let (a, mid) ← nbe.Engine.import_level engine left
            let (b, last) ← nbe.Engine.import_level mid right
            ok (last, .Max a b)
          | .IMax left right => do
            let (a, mid) ← nbe.Engine.import_level engine left
            let (b, last) ← nbe.Engine.import_level mid right
            ok (last, .IMax a b)) = ok (midEngine, midNode) ∧
          midEngine.t = engine.t ∧ ArenaWF midEngine.s.u.levels ∧ ImportMapFlat midEngine := by
        cases node with
        | Zero | Param =>
          have eq := (MBody.evalWith_lift_ok buildRun).1
          refine ⟨eq, ?_⟩
          cases Result.ok_injective eq
          exact ⟨rfl, targetOK, flatOK⟩
        | Succ child =>
          obtain ⟨⟨id, mid⟩, afterChild, childRun, tailRun⟩ := bind_call_ok buildRun
          obtain ⟨childEq, same, midWF, midFlat⟩ :=
            (ih () (engine, child) afterRead (id, mid) afterChild childRun).2 sourceOK targetOK flatOK legalRead
          dsimp only at childEq ⊢
          rw [childEq, bind_ok]
          have eq := (MBody.evalWith_lift_ok tailRun).1
          refine ⟨eq, ?_⟩
          cases Result.ok_injective eq
          exact ⟨same, midWF, midFlat⟩
        | Max left right | IMax left right =>
          obtain ⟨⟨a, mid⟩, afterLeft, leftRun, tailRun⟩ := bind_call_ok buildRun
          obtain ⟨⟨_, leftPrefix⟩, leftSpec⟩ := ih () (engine, left) afterRead (a, mid) afterLeft leftRun
          obtain ⟨leftEq, leftSame, midWF, midFlat⟩ := leftSpec sourceOK targetOK flatOK legalRead
          have midSource : ArenaWF mid.t.u.levels := by rw [leftSame]; exact sourceOK
          obtain ⟨⟨b, last⟩, afterRight, rightRun, doneRun⟩ := bind_call_ok tailRun
          obtain ⟨rightEq, rightSame, lastWF, lastFlat⟩ :=
            (ih () (mid, right) afterLeft (b, last) afterRight rightRun).2 midSource midWF midFlat
              (allReplies_suffix (leftPrefix ▸ legalRead))
          dsimp only at leftEq rightEq ⊢
          rw [leftEq, bind_ok]
          dsimp! (config := {zeta := true, iota := true, proj := true}) only
          rw [rightEq, bind_ok]
          have eq := (MBody.evalWith_lift_ok doneRun).1
          refine ⟨eq, ?_⟩
          cases Result.ok_injective eq
          exact ⟨rightSame.trans leftSame, lastWF, lastFlat⟩
      obtain ⟨rebuildEq, sourceSame, midWF, midFlat⟩ := rebuilt
      obtain ⟨⟨index, store⟩, _, levelRun, tailRun⟩ := bind_body_ok afterRebuild
      have levelEq : term.Universes.level midEngine.s.u midNode = ok (index, store) :=
        term.Universes.level_src midWF midFlat legalBuild levelRun
      obtain ⟨storeWF, storeFlat⟩ := term.Universes.level_wf midWF midFlat levelEq
      have done := (MBody.evalWith_lift_ok tailRun).1
      obtain ⟨result, next⟩ := out
      obtain ⟨sameTerms, sameStore⟩ := importLevelTailWF done
      refine ⟨?_, sameTerms.trans sourceSame, ?_, ?_⟩
      · refine (congrArg (fun x => Std.bind x _) rebuildEq).trans ?_
        rw [bind_ok]
        dsimp! (config := {zeta := true, iota := true, proj := true}) only
        rw [levelEq, bind_ok]
        simpa only [offsetEq] using done
      · dsimp only
        rw [sameStore]
        exact storeWF
      · unfold ImportMapFlat
        dsimp only
        rw [sameStore]
        exact storeFlat
  exact replay.2 sourceWF targetWF flat hq

/-- Replay an imported universe, including the target store and cache returned by the source. -/
theorem nbe.Engine.import_level_src {self : nbe.Engine} {l : U32}
    (sourceWF : ArenaWF self.t.u.levels) (targetWF : ArenaWF self.s.u.levels) (flat : (∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries))
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level self l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level self l).entry q = ok (r, rest)) :
    nbe.Engine.import_level self l = ok r :=
  (importLevelReplay sourceWF targetWF flat hq h).1

private abbrev ConstLevelBuffer := smallvec.SmallVec (Array U32 4#usize) U32

/-- Replay the loop that imports each constant argument and appends it to the output buffer. -/
theorem nbe.Engine.const_levels_loop_src {iter : core.slice.iter.Iter U32} {self : nbe.Engine}
    {levels : smallvec.SmallVec (Array U32 4#usize) U32}
    (sourceWF : ArenaWF self.t.u.levels) (targetWF : ArenaWF self.s.u.levels) (flat : (∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries))
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.Engine × smallvec.SmallVec (Array U32 4#usize) U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels_loop iter self levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels_loop iter self levels).entry q = ok (r, rest)) :
    nbe.Engine.const_levels_loop iter self levels = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter U32 × nbe.Engine × ConstLevelBuffer)
      (start : Cursor pureSignature) (out : nbe.Engine × ConstLevelBuffer) (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.t.u.levels → ArenaWF p.2.1.s.u.levels → ImportMapFlat p.2.1 →
        AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.const_levels_loop p.1 p.2.1 p.2.2 = ok out)
    _ ?_ () (iter, self, levels) q r rest h sourceWF targetWF flat hq
  intro _ ⟨cursor, engine, acc⟩ callCore ih start out finish run sourceOK targetOK flatOK legal
  dsimp only at run sourceOK targetOK flatOK ⊢
  rw [Kernel.nbe.Engine.const_levels_loop.eq_def]
  obtain ⟨⟨entry, nextIter⟩, nextEq, run⟩ := bind_lift_ok run
  rw [nextEq, bind_ok]
  cases entry with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some level =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
    obtain ⟨⟨index, nextEngine⟩, afterImport, importRun, afterLevel⟩ := bind_body_ok run
    obtain ⟨importEq, termsEq, nextWF, nextFlat⟩ := importLevelReplay sourceOK targetOK flatOK legal importRun
    have nextSource : ArenaWF nextEngine.t.u.levels := by rw [termsEq]; exact sourceOK
    obtain ⟨_, importPrefix⟩ := body_prefix _ _ importRun
    obtain ⟨nextAcc, pushEq, tailRun⟩ := bind_lift_ok afterLevel
    rw [importEq, bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    rw [pushEq, bind_ok]
    exact ih () (nextIter, nextEngine, nextAcc) afterImport out finish (MBody.evalWith_call_ok tailRun)
      nextSource nextWF nextFlat (allReplies_suffix (importPrefix ▸ legal))

/-- Replay constant-level lookup, including import and cache writeback on a miss. -/
theorem nbe.Engine.const_levels_src {self : nbe.Engine} {e : U32}
    (packedWF : ArenaWF self.t.scope.packed)
    (argsWF : ∀ a : scope_backend.Storage,
      term.Terms.Insts.CoreOpsDerefDerefStorage.deref self.t = ok a → ArenaWF a.level_args)
    (sourceWF : ArenaWF self.t.u.levels) (targetWF : ArenaWF self.s.u.levels) (flat : (∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries))
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.List × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels self e).entry q = ok (r, rest)) :
    nbe.Engine.const_levels self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels.eq_body] at h
  unfold nbe.Engine.const_levels
  obtain ⟨key, keyEq, h⟩ := body_bind_lift_ok h
  obtain ⟨cached, cachedEq, h⟩ := body_bind_lift_ok h
  rw [keyEq, bind_ok, cachedEq, bind_ok]
  cases cached with
  | some => exact (body_lift_ok h).1
  | none =>
    dsimp only at h ⊢
    obtain ⟨view, viewEq, h⟩ := body_bind_lift_ok h
    obtain ⟨args, afterArgs, argsRun, h⟩ := body_bind_ok h
    have sameTerms : view.t = self.t := by
      unfold nbe.Engine.view at viewEq
      cases Result.ok_injective viewEq
      rfl
    have argsEq : nbe.View.universe_args view e = ok args :=
      nbe.View.universe_args_src (sameTerms ▸ packedWF) (sameTerms ▸ argsWF) hq argsRun
    obtain ⟨_, argsPrefix⟩ := body_prefix _ _ argsRun
    have legalArgs := allReplies_suffix (argsPrefix ▸ hq)
    obtain ⟨empty, emptyEq, h⟩ := body_bind_lift_ok h
    rw [viewEq, bind_ok, argsEq, bind_ok, emptyEq, bind_ok]
    by_cases isEmpty : empty = true
    · rw [ite_eq_left isEmpty]
      exact (body_lift_ok ((body_dite_pos isEmpty).symm.trans h)).1
    · rw [ite_eq_right isEmpty]
      replace h := (body_dite_neg isEmpty).symm.trans h
      obtain ⟨size, sizeEq, h⟩ := body_bind_lift_ok h
      obtain ⟨buf, bufEq, h⟩ := body_bind_lift_ok h
      obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
      obtain ⟨out, _, loopRun, tailRun⟩ := body_bind_ok h
      have loopEq : nbe.Engine.const_levels_loop iter self buf = ok out :=
        nbe.Engine.const_levels_loop_src sourceWF targetWF flat legalArgs loopRun
      rw [sizeEq, bind_ok, bufEq, bind_ok, iterEq, bind_ok, loopEq, bind_ok]
      exact (body_lift_ok tailRun).1

end Leap.Host.Transfer

end
