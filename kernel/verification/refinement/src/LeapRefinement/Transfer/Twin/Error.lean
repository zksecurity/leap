module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.TermLevels

/-! Transfer lemmas for the `error` sources: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `error.universe_arity` formats a constant's name out of the environment's name arena. -/
theorem error.universe_arity_src {env1 : env.Environment} {n : U32} {expected actual : Usize}
    (hw : ArenaWF env1.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.universe_arity env1 n expected actual).eval
      (Leap.Host.Twin.Body.Kernel.error.universe_arity env1 n expected actual).entry q = ok (r, rest)) :
    error.universe_arity env1 n expected actual = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.error.universe_arity.eq_body] at h
  unfold error.universe_arity
  obtain ⟨na, hna, h⟩ := body_bind_lift_ok h
  rw [hna, bind_ok]
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  cases Result.ok_injective hna
  obtain ⟨a1, mid, hc, h⟩ := body_bind_ok h
  have hc' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names i = ok a1 :=
    arena_index_transfer .ArcStr hw.base hq hc
  rw [hc', bind_ok]
  exact (body_lift_ok h).1

private abbrev UniverseParamsIter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)

/-- Replay the search for a duplicate universe parameter, including the name read for its diagnostic. -/
theorem error.duplicate_universe_loop_src {params : Slice U32} {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {env1 : env.Environment} (hw : ArenaWF env1.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.duplicate_universe_loop params iter env1).eval
      (Leap.Host.Twin.Body.Kernel.error.duplicate_universe_loop params iter env1).entry q = ok (r, rest)) :
    error.duplicate_universe_loop params iter env1 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.error.duplicate_universe_loop.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (ArenaWF env1.names → AllReplies (LegalReply pureClosures own) q →
        error.duplicate_universe_loop params iter env1 = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : Slice U32 × UniverseParamsIter × env.Environment)
        (start : Cursor pureSignature) (out : error_ast.Error error.Diagnostic)
        (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (ArenaWF p.2.2.names → AllReplies (LegalReply pureClosures own) start →
            error.duplicate_universe_loop p.1 p.2.1 p.2.2 = ok out))
      _ ?_ () (params, iter, env1) q r rest h
    intro _ ⟨ps, it, ev⟩ callCore ih start out finish run
    refine ⟨member_prefix (fun j x q w mid hs => (ih j x q w mid hs).1) _ _ run, ?_⟩
    intro wf legal
    dsimp only at run wf ⊢
    rw [Kernel.error.duplicate_universe_loop.eq_def]
    obtain ⟨⟨entry, next⟩, nextEq, run⟩ := bind_lift_ok run
    rw [nextEq, bind_ok]
    cases entry with
    | none =>
      have noRun := (MBody.evalWith_lift_ok run).1
      simp at noRun
    | some entry =>
      obtain ⟨index, paramName⟩ := entry
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
      obtain ⟨offset, offsetEq, run⟩ := bind_lift_ok run
      obtain ⟨suffix, suffixEq, run⟩ := bind_lift_ok run
      obtain ⟨found, foundEq, run⟩ := bind_lift_ok run
      rw [offsetEq, bind_ok, suffixEq, bind_ok, foundEq, bind_ok]
      by_cases duplicate : found = true
      · replace run := (evalWith_dite_pos duplicate).symm.trans run
        obtain ⟨names, namesEq, run⟩ := bind_lift_ok run
        obtain ⟨nameIndex, indexEq, run⟩ := bind_lift_ok run
        obtain ⟨spelling, _, nameRun, tailRun⟩ := bind_body_ok run
        cases Result.ok_injective namesEq
        have spellingEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names nameIndex = ok spelling :=
          arena_index_transfer .ArcStr wf.base legal nameRun
        simpa only [ite_eq_left duplicate, namesEq, bind_ok, indexEq, spellingEq]
          using (MBody.evalWith_lift_ok tailRun).1
      · replace run := (evalWith_dite_neg duplicate).symm.trans run
        have recursive := MBody.evalWith_call_ok run
        simpa only [ite_eq_right duplicate] using (ih () (ps, next, ev) start out finish recursive).2 wf legal
  exact replay.2 hw hq

/-- Replay the iterator initialization and the search for a duplicate universe parameter. -/
theorem error.duplicate_universe_src {env1 : env.Environment} {params : Slice U32}
    (hw : ArenaWF env1.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.duplicate_universe env1 params).eval
      (Leap.Host.Twin.Body.Kernel.error.duplicate_universe env1 params).entry q = ok (r, rest)) :
    error.duplicate_universe env1 params = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.error.duplicate_universe.eq_body] at h
  unfold error.duplicate_universe
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  obtain ⟨enumerated, enumerateEq, h⟩ := body_bind_lift_ok h
  rw [iterEq, bind_ok, enumerateEq, bind_ok]
  exact error.duplicate_universe_loop_src hw hq h

private abbrev SeenLevels := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev ErrorLevels := verified_arena.Arena level_ast.Univ

/-- Replay the universe traversal, including both arena reads on the undefined-parameter branch. -/
theorem error.undefined_universe_loop_src {params : Slice U32} {todo : alloc.vec.Vec U32}
    {env1 : env.Environment} {levels : verified_arena.Arena level_ast.Univ} {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (namesWF : ArenaWF env1.names) (levelsWF : ArenaWF levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.undefined_universe_loop params todo env1 levels seen).eval
      (Leap.Host.Twin.Body.Kernel.error.undefined_universe_loop params todo env1 levels seen).entry q =
        ok (r, rest)) :
    error.undefined_universe_loop params todo env1 levels seen = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.error.undefined_universe_loop.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (ArenaWF env1.names → ArenaWF levels → AllReplies (LegalReply pureClosures own) q →
        error.undefined_universe_loop params todo env1 levels seen = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : Slice U32 × alloc.vec.Vec U32 × env.Environment × ErrorLevels × SeenLevels)
        (start : Cursor pureSignature) (out : error_ast.Error error.Diagnostic)
        (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (ArenaWF p.2.2.1.names → ArenaWF p.2.2.2.1 → AllReplies (LegalReply pureClosures own) start →
            error.undefined_universe_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out))
      _ ?_ () (params, todo, env1, levels, seen) q r rest h
    intro _ ⟨ps, pending, ev, ls, visited⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro namesOK levelsOK legal
    dsimp only at run namesOK levelsOK ⊢
    rw [Kernel.error.undefined_universe_loop.eq_def]
    obtain ⟨⟨entry, todoNext⟩, popEq, run⟩ := bind_lift_ok run
    rw [popEq, bind_ok]
    cases entry with
    | none =>
      have noRun := (MBody.evalWith_lift_ok run).1
      simp at noRun
    | some level =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
      obtain ⟨⟨inserted, seenNext⟩, insertEq, run⟩ := bind_lift_ok run
      rw [insertEq, bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
      by_cases fresh : inserted = true
      · rw [ite_eq_left fresh]
        replace run := (evalWith_dite_pos fresh).symm.trans run
        obtain ⟨offset, offsetEq, run⟩ := bind_lift_ok run
        obtain ⟨node, afterRead, nodeRun, afterNode⟩ := bind_body_ok run
        have nodeEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            level_ast.Univ.Insts.Leap_kernelStoragePageRecord ls offset = ok node :=
          arena_index_transfer .Univ levelsOK.base legal nodeRun
        obtain ⟨_, readPrefix⟩ := body_prefix _ _ nodeRun
        have legalRead := allReplies_suffix (readPrefix ▸ legal)
        rw [offsetEq, bind_ok, nodeEq, bind_ok]
        obtain ⟨selected, afterSelect, selectRun, afterSelection⟩ := MBody.evalWith_bind_ok afterNode
        obtain ⟨_, selectPrefix⟩ := member_prefix consumed _ _ selectRun
        have legalSelect := allReplies_suffix (selectPrefix ▸ legalRead)
        refine (congrArg (fun x => Std.bind x _) (show _ = ok selected from ?_)).trans ?_
        · cases node with
          | Zero | Succ | Max | IMax => exact (MBody.evalWith_lift_ok selectRun).1
          | Param paramName =>
            dsimp only at selectRun ⊢
            obtain ⟨declared, containsEq, selectRun⟩ := bind_lift_ok selectRun
            rw [containsEq, bind_ok]
            by_cases present : declared = true
            · replace selectRun := (evalWith_dite_pos present).symm.trans selectRun
              simpa only [ite_eq_left present] using (MBody.evalWith_lift_ok selectRun).1
            · replace selectRun := (evalWith_dite_neg present).symm.trans selectRun
              obtain ⟨names, namesEq, namesRun⟩ := bind_lift_ok selectRun
              obtain ⟨nameIndex, indexEq, indexRun⟩ := bind_lift_ok namesRun
              obtain ⟨spelling, _, nameRun, tailRun⟩ := bind_body_ok indexRun
              cases Result.ok_injective namesEq
              have spellingEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                  alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names nameIndex = ok spelling :=
                arena_index_transfer .ArcStr namesOK.base legalRead nameRun
              simpa only [ite_eq_right present, namesEq, bind_ok, indexEq, spellingEq]
                using (MBody.evalWith_lift_ok tailRun).1
        · rw [bind_ok]
          obtain ⟨children, childrenEq, afterChildren⟩ := bind_lift_ok afterSelection
          obtain ⟨next, nextEq, afterNext⟩ := bind_lift_ok afterChildren
          rw [childrenEq, bind_ok, nextEq, bind_ok]
          cases next with
          | inl work =>
            obtain ⟨todoAgain, seenAgain⟩ := work
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at afterNext ⊢
            exact (ih () (ps, todoAgain, ev, ls, seenAgain) afterSelect out finish
              (MBody.evalWith_call_ok afterNext)).2 namesOK levelsOK legalSelect
          | inr diagnostic => exact (MBody.evalWith_lift_ok afterNext).1
      · rw [ite_eq_right fresh]
        replace run := (evalWith_dite_neg fresh).symm.trans run
        exact (ih () (ps, todoNext, ev, ls, seenNext) start out finish
          (MBody.evalWith_call_ok run)).2 namesOK levelsOK legal
  exact replay.2 namesWF levelsWF hq

/-- Replay the initial work list and the search for an undefined universe parameter. -/
theorem error.undefined_universe_src {env1 : env.Environment} {levels : verified_arena.Arena level_ast.Univ} {level : U32}
    {params : Slice U32} (namesWF : ArenaWF env1.names) (levelsWF : ArenaWF levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.undefined_universe env1 levels level params).eval
      (Leap.Host.Twin.Body.Kernel.error.undefined_universe env1 levels level params).entry q = ok (r, rest)) :
    error.undefined_universe env1 levels level params = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.error.undefined_universe.eq_body] at h
  unfold error.undefined_universe
  obtain ⟨singleton, sliceEq, h⟩ := body_bind_lift_ok h
  obtain ⟨seen, seenEq, h⟩ := body_bind_lift_ok h
  rw [sliceEq, bind_ok]
  dsimp only
  rw [seenEq, bind_ok]
  exact error.undefined_universe_loop_src namesWF levelsWF hq h

abbrev ImporterTargetFlat (i : error.Importer) :=
  ∀ fm, (alloc.sync.Arc.deref i.target.u.map.base).flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

/-- The universe importer keeps its source and target expression storage,
and preserves the target universe arena and its flat map reads. -/
theorem error.Importer.level_loop_frame :
    ∀ (todo : alloc.vec.Vec (U32 × Bool)) (importer out : error.Importer),
      error.Importer.level_loop todo importer = ok out →
      ArenaWF importer.target.u.levels → ImporterTargetFlat importer →
      out.source = importer.source ∧ out.target.scope = importer.target.scope ∧
        ArenaWF out.target.u.levels ∧ ImporterTargetFlat out := by
  partial_induct error.Importer.level_loop
  intro loop ih todo importer out run levels flat
  obtain ⟨⟨entry, todoNext⟩, _, run⟩ := bind_eq_ok run
  cases entry with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl, rfl, levels, flat⟩
  | some entry =>
    rcases entry with ⟨level, ready⟩
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    split at run
    · exact ih _ _ _ run levels flat
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      split at run
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, universes⟩, levelRun, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, map⟩, _, run⟩ := bind_eq_ok run
        obtain ⟨levelsNext, flatNext⟩ := term.Universes.level_wf levels flat levelRun
        exact ih todoNext { importer with target := { importer.target with u := universes }, levels := map }
          out run levelsNext flatNext
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        exact ih _ _ _ run levels flat

/-- Importing one universe handle preserves the universe work-list loop's page-read frame. -/
theorem error.Importer.level_frame {importer out : error.Importer} {root index : U32}
    (run : error.Importer.level importer root = ok (index, out))
    (levels : ArenaWF importer.target.u.levels) (flat : ImporterTargetFlat importer) :
    out.source = importer.source ∧ out.target.scope = importer.target.scope ∧
      ArenaWF out.target.u.levels ∧ ImporterTargetFlat out := by
  unfold error.Importer.level at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, loop, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact error.Importer.level_loop_frame _ _ _ loop levels flat

/-- Importing a constant's level arguments keeps the source and expression storage and
preserves the target's universe page-read premises. -/
theorem error.Importer.expr_loop0_loop0_frame
    {root e e₁ n n₁ : U32} {todo : alloc.vec.Vec (U32 × Bool)}
    {ready ready₁ : Bool} {args : expr_ast.universe_args.UniverseArgs}
    {slice : Slice U32} {t t₁ : term.Terms} :
    ∀ (iter : core.slice.iter.Iter U32) (importer : error.Importer) (imported : alloc.vec.Vec U32)
      (out : error.Importer × alloc.vec.Vec U32),
      error.Importer.expr_loop0_loop0 iter importer root todo e ready e₁ ready₁ n n₁ args imported slice t t₁ =
        ok out →
      ArenaWF importer.target.u.levels → ImporterTargetFlat importer →
      out.1.source = importer.source ∧ out.1.target.scope = importer.target.scope ∧
        ArenaWF out.1.target.u.levels ∧ ImporterTargetFlat out.1 := by
  partial_induct error.Importer.expr_loop0_loop0
  intro loop ih iter importer imported out run levels flat
  obtain ⟨⟨entry, iterNext⟩, _, run⟩ := bind_eq_ok run
  cases entry with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl, rfl, levels, flat⟩
  | some level =>
    obtain ⟨⟨_, importerNext⟩, levelRun, run⟩ := bind_eq_ok run
    obtain ⟨importedNext, _, run⟩ := bind_eq_ok run
    obtain ⟨source, scope, levelsNext, flatNext⟩ := error.Importer.level_frame levelRun levels flat
    obtain ⟨outSource, outScope, outLevels, outFlat⟩ :=
      ih iterNext importerNext importedNext out run levelsNext flatNext
    exact ⟨outSource.trans source, outScope.trans scope, outLevels, outFlat⟩

/-- Replay the work-list traversal that imports universe handles into the destination store. -/
theorem error.Importer.level_loop_src {todo : alloc.vec.Vec (U32 × Bool)} {i : error.Importer}
    (sourceWF : ArenaWF i.source.u.levels) (targetWF : ArenaWF i.target.u.levels)
    (flat : (∀ fm, (alloc.sync.Arc.deref i.target.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries))
    {own : Option InputId} {q rest : Cursor pureSignature} {r : error.Importer}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.Importer.level_loop todo i).eval
      (Leap.Host.Twin.Body.Kernel.error.Importer.level_loop todo i).entry q = ok (r, rest)) :
    error.Importer.level_loop todo i = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.error.Importer.level_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.Vec (U32 × Bool) × error.Importer)
      (start : Cursor pureSignature) (out : error.Importer) (_ : Cursor pureSignature) =>
      ArenaWF p.2.source.u.levels → ArenaWF p.2.target.u.levels → ImporterTargetFlat p.2 →
        AllReplies (LegalReply pureClosures own) start → error.Importer.level_loop p.1 p.2 = ok out)
    _ ?_ () (todo, i) q r rest h sourceWF targetWF flat hq
  intro _ ⟨pending, importer⟩ callCore ih start out finish run sourceOK targetOK flatOK legal
  dsimp only at run sourceOK targetOK flatOK ⊢
  rw [Kernel.error.Importer.level_loop.eq_def]
  obtain ⟨⟨entry, todoNext⟩, popEq, run⟩ := bind_lift_ok run
  rw [popEq, bind_ok]
  cases entry with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some entry =>
    obtain ⟨level, ready⟩ := entry
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
    obtain ⟨seen, seenEq, run⟩ := bind_lift_ok run
    rw [seenEq, bind_ok]
    by_cases cached : seen = true
    · rw [ite_eq_left cached]
      exact ih () (todoNext, importer) start out finish
        (MBody.evalWith_call_ok ((evalWith_dite_pos cached).symm.trans run)) sourceOK targetOK flatOK legal
    · rw [ite_eq_right cached]
      replace run := (evalWith_dite_neg cached).symm.trans run
      obtain ⟨offset, offsetEq, run⟩ := bind_lift_ok run
      obtain ⟨node, afterRead, nodeRun, afterNode⟩ := bind_body_ok run
      have nodeEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          level_ast.Univ.Insts.Leap_kernelStoragePageRecord importer.source.u.levels offset = ok node :=
        arena_index_transfer .Univ sourceOK.base legal nodeRun
      obtain ⟨_, readPrefix⟩ := body_prefix _ _ nodeRun
      have legalRead := allReplies_suffix (readPrefix ▸ legal)
      rw [offsetEq, bind_ok, nodeEq, bind_ok]
      by_cases childrenDone : ready = true
      · rw [ite_eq_left childrenDone]
        replace afterNode := (evalWith_dite_pos childrenDone).symm.trans afterNode
        obtain ⟨importedNode, rebuildEq, afterRebuild⟩ := bind_lift_ok afterNode
        rw [rebuildEq, bind_ok]
        obtain ⟨⟨handle, store⟩, afterIntern, internRun, afterLevel⟩ := bind_body_ok afterRebuild
        have levelEq : term.Universes.level importer.target.u importedNode = ok (handle, store) :=
          term.Universes.level_src targetOK flatOK legalRead internRun
        obtain ⟨storeWF, storeFlat⟩ := term.Universes.level_wf targetOK flatOK levelEq
        obtain ⟨_, internPrefix⟩ := body_prefix _ _ internRun
        obtain ⟨⟨_, imported⟩, insertEq, tailRun⟩ := bind_lift_ok afterLevel
        rw [levelEq, bind_ok]
        dsimp! (config := {zeta := true, iota := true, proj := true}) only
        rw [insertEq, bind_ok]
        dsimp! (config := {zeta := true, iota := true, proj := true}) only
        exact ih () (todoNext, { importer with target := { importer.target with u := store }, levels := imported })
          afterIntern out finish (MBody.evalWith_call_ok tailRun)
          sourceOK storeWF storeFlat (allReplies_suffix (internPrefix ▸ legalRead))
      · rw [ite_eq_right childrenDone]
        replace afterNode := (evalWith_dite_neg childrenDone).symm.trans afterNode
        obtain ⟨again, againEq, run⟩ := bind_lift_ok afterNode
        obtain ⟨children, childrenEq, run⟩ := bind_lift_ok run
        obtain ⟨next, nextEq, run⟩ := bind_lift_ok run
        rw [againEq, bind_ok, childrenEq, bind_ok, nextEq, bind_ok]
        exact ih () (next, importer) afterRead out finish (MBody.evalWith_call_ok run)
          sourceOK targetOK flatOK legalRead

/-- Replay the initial work list, universe import, and lookup of the imported root. -/
theorem error.Importer.level_src {self : error.Importer} {root : U32}
    (sourceWF : ArenaWF self.source.u.levels) (targetWF : ArenaWF self.target.u.levels)
    (flat : (∀ fm, (alloc.sync.Arc.deref self.target.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries))
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × error.Importer}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.error.Importer.level self root).eval
      (Leap.Host.Twin.Body.Kernel.error.Importer.level self root).entry q = ok (r, rest)) :
    error.Importer.level self root = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.error.Importer.level.eq_body] at h
  unfold error.Importer.level
  obtain ⟨singleton, sliceEq, h⟩ := body_bind_lift_ok h
  obtain ⟨importer, _, loopRun, tailRun⟩ := body_bind_ok h
  have loopEq : error.Importer.level_loop (alloc.slice.Slice.into_vec singleton) self = ok importer :=
    error.Importer.level_loop_src sourceWF targetWF flat hq loopRun
  rw [sliceEq, bind_ok]
  dsimp only
  rw [loopEq, bind_ok]
  exact (body_lift_ok tailRun).1

end Leap.Host.Transfer
