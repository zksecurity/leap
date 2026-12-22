import LeapRefinement.Transfer.Twin.EnvInstallM4
import LeapRefinement.Transfer.Twin.InductiveRecursorNames
import LeapRefinement.Transfer.Twin.ParseViewsLoops
import LeapRefinement.Host.Twin.Bodies.L008_0
import Layered.Check.EnvInsert
import Layered.Check.KnownResolutions
import Layered.Check.ModuleDeclareFacts
import Layered.Check.PackageContext

/-! Source replay for declaration insertion and the inductive family and constructor loops. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Check

private abbrev InsertVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

/-- Replay insertion and the context refresh triggered by a spelling. -/
theorem parse.Input.insert_decl_arc_src {s out : parse.Input} {row : alloc.sync.Arc env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl_arc s row).eval
      (Twin.Body.Kernel.parse.Input.insert_decl_arc s row).entry q = .ok ((r, out), rest)) :
    s.insert_decl_arc row = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.insert_decl_arc.eq_body] at run
  rw [parse.Input.insert_decl_arc.eq_def]
  obtain ⟨_, getRow, run⟩ := body_bind_lift_ok run
  rw [getRow, bind_ok]
  obtain ⟨⟨verdict, ev⟩, _, insert, run⟩ := body_bind_ok run
  have source := env.Environment.insert_arc_src declMap names legal insert
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases verdict with
  | Err err => exact (body_lift_ok run).1
  | Ok u =>
    cases u
    dsimp only at run ⊢
    obtain ⟨_, pre⟩ := body_prefix _ _ insert
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨namesEq, mapEq, _, _⟩ := env_insert_arc_name_tables source
    obtain ⟨flag, _, spelling, run⟩ := body_bind_ok run
    rw [synthetic.is_spelling_src (namesEq.symm ▸ names) legal spelling, bind_ok]
    by_cases refreshed : flag = true
    · rw [ite_eq_left refreshed]
      replace run := (body_dite_pos refreshed).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ spelling
      obtain ⟨next, _, refresh, run⟩ := body_bind_ok run
      have sourceInsert : env.Environment.insert s.env row.deref = Result.ok (.Ok (), ev) := by
        simpa only [env.Environment.insert, lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] using source
      have declsEq := env_insert_decls_flat_ok sourceInsert
      have refreshEq : parse.views.Input.refresh_context { s with env := ev } false = .ok next := by
        refine parse.views.Input.refresh_context_src ?_ ?_ closures
          (allReplies_suffix (pre ▸ legal)) refresh
        · intro m hm fm hf
          cases Result.ok_injective hm
          exact nameMap fm (mapEq ▸ hf)
        · intro m hm fm hf
          cases Result.ok_injective hm
          exact declMap fm (declsEq.symm.trans hf)
      rw [refreshEq, bind_ok]
      exact (body_lift_ok run).1
    · rw [ite_eq_right refreshed]
      exact (body_lift_ok ((body_dite_neg refreshed).symm.trans run)).1

/-- A legal twin run gives the source's declaration insertion result. -/
theorem parse.Input.insert_decl_src {s out : parse.Input} {row : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl s row).eval
      (Twin.Body.Kernel.parse.Input.insert_decl s row).entry q = .ok ((r, out), rest)) :
    s.insert_decl row = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.insert_decl.eq_body] at run
  rw [parse.Input.insert_decl.eq_def]
  obtain ⟨_, rowEq, run⟩ := body_bind_lift_ok run
  rw [rowEq, bind_ok]
  exact parse.Input.insert_decl_arc_src names nameMap declMap closures legal run

private structure InsertReads (s : parse.Input) : Prop where
  names : ArenaWF s.env.names
  nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  declMap : ∀ fm, s.env.decls.deref.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  closures : ∀ current, s.views.current = some current →
    FlatBaseOK GetKind.VecU64.kind.record s.views.closures

private theorem InsertReads.after_insert {s out : parse.Input} {row : env.Decl}
    (wf : InsertReads s) (source : s.insert_decl row = Result.ok (.Ok (), out)) : InsertReads out := by
  have envEq := insert_decl_env source
  have arcEq : s.env.insert_arc (alloc.sync.Arc.new row) = Result.ok (.Ok (), out.env) := by
    simpa only [env.Environment.insert, lift, bind_ok] using envEq
  obtain ⟨namesEq, mapEq, _, _⟩ := env_insert_arc_name_tables arcEq
  have declsEq := env_insert_decls_flat_ok envEq
  obtain ⟨frame, _⟩ := insert_decl_frame source
  have viewsEq : out.views = s.views := congrArg (·.views) frame
  exact ⟨namesEq.symm ▸ wf.names, mapEq.symm ▸ wf.nameMap, declsEq.symm ▸ wf.declMap,
    viewsEq.symm ▸ wf.closures⟩

private abbrev FamilyIter :=
  core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32)

/-- Replay the constructor-list check and installation of each inductive family. -/
theorem inductive.declare_checked_inductives_loop_src
    {s : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {familyNames : Slice U32}
    {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32)}
    {recursive : Bool} {result : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_checked_inductives_loop
      inds ctors familyNames iter s recursive result).eval
      (Twin.Body.Kernel.inductive.declare_checked_inductives_loop
        inds ctors familyNames iter s recursive result).entry q = .ok (out, rest)) :
    inductive.declare_checked_inductives_loop inds ctors familyNames iter s recursive result = .ok out := by
  rw [Twin.Body.Kernel.inductive.declare_checked_inductives_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × Slice inductive.Ctor × Slice U32 × FamilyIter ×
      parse.Input × Bool × U32)
      (cursor : Cursor pureSignature) (out : Sum parse.Input (InsertVerdict × parse.Input))
      (_ : Cursor pureSignature) :=
    let (inds, ctors, familyNames, iter, input, recursive, result) := p
    InsertReads input → AllReplies (LegalReply pureClosures own) cursor →
      inductive.declare_checked_inductives_loop inds ctors familyNames iter input recursive result = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (inds, ctors, familyNames, iter, s, recursive, result)
    q out rest run ⟨names, nameMap, declMap, closures⟩ legal
  intro _ ⟨inds, ctors, familyNames, iter, s, recursive, result⟩ calls ih cursor out tail run wf legal
  dsimp only at wf run ⊢
  rw [inductive.declare_checked_inductives_loop.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    obtain ⟨ind, index⟩ := p
    dsimp only at run ⊢
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, ctorsEq, run⟩ := bind_lift_ok run
    rw [ctorsEq, bind_ok]
    obtain ⟨mismatch, equal, run⟩ := bind_lift_ok run
    rw [equal, bind_ok]
    obtain ⟨phase, _, check, run⟩ := MBody.evalWith_bind_ok run
    by_cases different : mismatch = true
    · rw [ite_eq_left different]
      have stepEq := (MBody.evalWith_lift_ok ((evalWith_dite_pos different).symm.trans check)).1
      rw [stepEq, bind_ok]
      cases phase with
      | inl failure => exact (MBody.evalWith_lift_ok run).1
      | inr payload =>
        obtain ⟨_, _, stepEq⟩ := bind_eq_ok stepEq
        cases Result.ok_injective stepEq
    · rw [ite_eq_right different, Aeneas.Std.bind_assoc]
      replace check := (evalWith_dite_neg different).symm.trans check
      obtain ⟨_, declaration, check⟩ := bind_lift_ok check
      rw [declaration, bind_ok]
      obtain ⟨ctorsFirst, firstClone, check⟩ := bind_lift_ok check
      rw [firstClone, bind_ok]
      iterate 3
        obtain ⟨_, pureStep, check⟩ := bind_lift_ok check
        rw [pureStep, bind_ok]
      obtain ⟨ctorsAgain, secondClone, check⟩ := bind_lift_ok check
      have same := Result.ok_injective (secondClone.symm.trans firstClone)
      subst ctorsAgain
      rw [bind_ok]
      obtain ⟨_, namesVec, check⟩ := bind_lift_ok check
      rw [namesVec, bind_ok]
      obtain ⟨⟨verdict, next⟩, _, insert, check⟩ := bind_body_ok check
      have source := parse.Input.insert_decl_src wf.names wf.nameMap wf.declMap wf.closures legal insert
      rw [source, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok check
      cases verdict with
      | Err err =>
        have refused : Result.ok (.inl (.Err err, next)) = Result.ok phase := stepEq
        have same := Result.ok_injective refused
        subst phase
        simpa only [bind_ok] using (MBody.evalWith_lift_ok run).1
      | Ok u =>
        cases u
        have accepted : Result.ok (.inr (next, recursive, result, iter)) = Result.ok phase := stepEq
        have same := Result.ok_injective accepted
        subst phase
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
        obtain ⟨_, pre⟩ := body_prefix _ _ insert
        exact ih () _ _ _ _ (MBody.evalWith_call_ok run)
          (wf.after_insert source) (allReplies_suffix (pre ▸ legal))

/-- Replay the initial universe check and the checked family installation. -/
theorem inductive.declare_checked_inductives_src
    {s out : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {familyNames indexLevels : Slice U32} {recursive : Bool} {result : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_checked_inductives s inds ctors familyNames
      recursive result indexLevels).eval
      (Twin.Body.Kernel.inductive.declare_checked_inductives s inds ctors familyNames
        recursive result indexLevels).entry q = .ok ((r, out), rest)) :
    inductive.declare_checked_inductives s inds ctors familyNames recursive result indexLevels = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare_checked_inductives.eq_body] at run
  rw [inductive.declare_checked_inductives.eq_def]
  obtain ⟨i, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨level, _, levelRun, run⟩ := body_bind_ok run
  have levelEq : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord
      s.t.u.levels i = .ok level := arena_try_get_transfer .Univ levels.base legal levelRun
  rw [levelEq, bind_ok]
  dsimp only
  by_cases missing : core.option.Option.is_none level = true
  · rw [ite_eq_left missing]
    exact (body_lift_ok ((body_dite_pos missing).symm.trans run)).1
  · rw [ite_eq_right missing]
    replace run := (body_dite_neg missing).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ levelRun
    iterate 2
      obtain ⟨_, pureStep, run⟩ := body_bind_lift_ok run
      rw [pureStep, bind_ok]
    obtain ⟨_, _, loop, run⟩ := body_bind_ok run
    rw [inductive.declare_checked_inductives_loop_src names nameMap declMap closures
      (allReplies_suffix (pre ▸ legal)) loop, bind_ok]
    exact (body_lift_ok run).1


/-- Replay each declaration insertion and stop on the first refusal. -/
theorem inductive.declare_inductives_loop_src
    {s out : parse.Input} {inds : Slice inductive.Ind} {iter : FamilyIter}
    {recursive : Bool} {result : U32} {familyNames : alloc.vec.Vec U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_inductives_loop inds iter s recursive result familyNames).eval
      (Twin.Body.Kernel.inductive.declare_inductives_loop inds iter s recursive result familyNames).entry q = .ok ((r, out), rest)) :
    inductive.declare_inductives_loop inds iter s recursive result familyNames = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare_inductives_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × FamilyIter × parse.Input × Bool × U32 × alloc.vec.Vec U32)
      (cursor : Cursor pureSignature) (out : InsertVerdict × parse.Input) (_ : Cursor pureSignature) :=
    let (inds, iter, input, recursive, result, familyNames) := p
    InsertReads input → AllReplies (LegalReply pureClosures own) cursor →
      inductive.declare_inductives_loop inds iter input recursive result familyNames = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (inds, iter, s, recursive, result, familyNames)
    q (r, out) rest run ⟨names, nameMap, declMap, closures⟩ legal
  intro _ ⟨inds, iter, s, recursive, result, familyNames⟩ calls ih cursor out tail run wf legal
  dsimp only at wf run ⊢
  rw [inductive.declare_inductives_loop.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    obtain ⟨ind, index⟩ := p
    dsimp only at run ⊢
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, rowEq, run⟩ := bind_lift_ok run
    rw [rowEq, bind_ok]
    obtain ⟨ctorsFirst, firstClone, run⟩ := bind_lift_ok run
    rw [firstClone, bind_ok]
    iterate 3
      obtain ⟨_, pureStep, run⟩ := bind_lift_ok run
      rw [pureStep, bind_ok]
    obtain ⟨ctorsAgain, secondClone, run⟩ := bind_lift_ok run
    have same := Result.ok_injective (secondClone.symm.trans firstClone)
    subst ctorsAgain
    rw [bind_ok]
    obtain ⟨_, allEq, run⟩ := bind_lift_ok run
    rw [allEq, bind_ok]
    obtain ⟨⟨verdict, next⟩, _, insert, run⟩ := bind_body_ok run
    have source := parse.Input.insert_decl_src wf.names wf.nameMap wf.declMap wf.closures legal insert
    rw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases verdict with
    | Err err => exact (MBody.evalWith_lift_ok run).1
    | Ok u =>
      cases u
      obtain ⟨_, pre⟩ := body_prefix _ _ insert
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run)
        (wf.after_insert source) (allReplies_suffix (pre ▸ legal))

/-- Replay the declaration scan over the submitted slice. -/
theorem inductive.declare_inductives_src
    {s out : parse.Input} {inds : Slice inductive.Ind} {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_inductives s inds recursive result indexLevels).eval
      (Twin.Body.Kernel.inductive.declare_inductives s inds recursive result indexLevels).entry q = .ok ((r, out), rest)) :
    inductive.declare_inductives s inds recursive result indexLevels = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare_inductives.eq_body] at run
  rw [inductive.declare_inductives.eq_def]
  obtain ⟨firstIter, firstEq, run⟩ := body_bind_lift_ok run
  rw [firstEq, bind_ok]
  iterate 2
    obtain ⟨_, stepEq, run⟩ := body_bind_lift_ok run
    rw [stepEq, bind_ok]
  obtain ⟨secondIter, secondEq, run⟩ := body_bind_lift_ok run
  have same := Result.ok_injective (secondEq.symm.trans firstEq)
  subst secondIter
  rw [bind_ok]
  obtain ⟨_, zipEq, run⟩ := body_bind_lift_ok run
  rw [zipEq, bind_ok]
  exact inductive.declare_inductives_loop_src names nameMap declMap closures legal run

/-- Replay each declaration insertion and stop on the first refusal. -/
theorem inductive.declare_constructors_loop_src
    {s out : parse.Input} {iter : core.slice.iter.Iter inductive.Ctor}
    {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_constructors_loop iter s np).eval
      (Twin.Body.Kernel.inductive.declare_constructors_loop iter s np).entry q = .ok ((r, out), rest)) :
    inductive.declare_constructors_loop iter s np = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare_constructors_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter inductive.Ctor × parse.Input × Usize)
      (cursor : Cursor pureSignature) (out : InsertVerdict × parse.Input) (_ : Cursor pureSignature) :=
    let (iter, input, np) := p
    InsertReads input → AllReplies (LegalReply pureClosures own) cursor →
      inductive.declare_constructors_loop iter input np = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, np)
    q (r, out) rest run ⟨names, nameMap, declMap, closures⟩ legal
  intro _ ⟨iter, s, np⟩ calls ih cursor out tail run wf legal
  dsimp only at wf run ⊢
  rw [inductive.declare_constructors_loop.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    dsimp only at run ⊢
    obtain ⟨_, rowEq, run⟩ := bind_lift_ok run
    rw [rowEq, bind_ok]
    obtain ⟨⟨verdict, next⟩, _, insert, run⟩ := bind_body_ok run
    have source := parse.Input.insert_decl_src wf.names wf.nameMap wf.declMap wf.closures legal insert
    rw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases verdict with
    | Err err => exact (MBody.evalWith_lift_ok run).1
    | Ok u =>
      cases u
      obtain ⟨_, pre⟩ := body_prefix _ _ insert
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run)
        (wf.after_insert source) (allReplies_suffix (pre ▸ legal))

/-- Replay the declaration scan over the submitted slice. -/
theorem inductive.declare_constructors_src
    {s out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_constructors s ctors np).eval
      (Twin.Body.Kernel.inductive.declare_constructors s ctors np).entry q = .ok ((r, out), rest)) :
    inductive.declare_constructors s ctors np = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare_constructors.eq_body] at run
  rw [inductive.declare_constructors.eq_def]
  obtain ⟨_, stepEq, run⟩ := body_bind_lift_ok run
  rw [stepEq, bind_ok]
  exact inductive.declare_constructors_loop_src names nameMap declMap closures legal run

/-- Replay each temporary axiom former insertion and stop on the first refusal. -/
theorem inductive.declare_inductive_formers_as_axioms_loop_src
    {s out : parse.Input} {iter : core.slice.iter.Iter inductive.Ind}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_inductive_formers_as_axioms_loop iter s).eval
      (Twin.Body.Kernel.inductive.declare_inductive_formers_as_axioms_loop iter s).entry q = .ok ((r, out), rest)) :
    inductive.declare_inductive_formers_as_axioms_loop iter s = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare_inductive_formers_as_axioms_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter inductive.Ind × parse.Input)
      (cursor : Cursor pureSignature) (out : InsertVerdict × parse.Input) (_ : Cursor pureSignature) :=
    let (iter, input) := p
    InsertReads input → AllReplies (LegalReply pureClosures own) cursor →
      inductive.declare_inductive_formers_as_axioms_loop iter input = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s)
    q (r, out) rest run ⟨names, nameMap, declMap, closures⟩ legal
  intro _ ⟨iter, s⟩ calls ih cursor out tail run wf legal
  dsimp only at wf run ⊢
  rw [inductive.declare_inductive_formers_as_axioms_loop.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    dsimp only at run ⊢
    obtain ⟨_, rowEq, run⟩ := bind_lift_ok run
    rw [rowEq, bind_ok]
    obtain ⟨⟨verdict, next⟩, _, insert, run⟩ := bind_body_ok run
    have source := parse.Input.insert_decl_src wf.names wf.nameMap wf.declMap wf.closures legal insert
    rw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases verdict with
    | Err err => exact (MBody.evalWith_lift_ok run).1
    | Ok u =>
      cases u
      obtain ⟨_, pre⟩ := body_prefix _ _ insert
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run)
        (wf.after_insert source) (allReplies_suffix (pre ▸ legal))

/-- Replay temporary axiom former installation over the submitted inductive slice. -/
theorem inductive.declare_inductive_formers_as_axioms_src
    {s out : parse.Input} {inds : Slice inductive.Ind}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_inductive_formers_as_axioms s inds).eval
      (Twin.Body.Kernel.inductive.declare_inductive_formers_as_axioms s inds).entry q = .ok ((r, out), rest)) :
    inductive.declare_inductive_formers_as_axioms s inds = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare_inductive_formers_as_axioms.eq_body] at run
  rw [inductive.declare_inductive_formers_as_axioms.eq_def]
  obtain ⟨_, stepEq, run⟩ := body_bind_lift_ok run
  rw [stepEq, bind_ok]
  exact inductive.declare_inductive_formers_as_axioms_loop_src names nameMap declMap closures legal run

/-- Replay each recursor declaration insertion and stop on the first refusal. -/
theorem inductive.declare_loop_src
    {s out : parse.Input} {iter : core.slice.iter.Iter env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_loop iter s).eval
      (Twin.Body.Kernel.inductive.declare_loop iter s).entry q = .ok ((r, out), rest)) :
    inductive.declare_loop iter s = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input)
      (cursor : Cursor pureSignature) (out : InsertVerdict × parse.Input) (_ : Cursor pureSignature) :=
    let (iter, input) := p
    InsertReads input → AllReplies (LegalReply pureClosures own) cursor →
      inductive.declare_loop iter input = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s)
    q (r, out) rest run ⟨names, nameMap, declMap, closures⟩ legal
  intro _ ⟨iter, s⟩ calls ih cursor out tail run wf legal
  dsimp only at wf run ⊢
  rw [inductive.declare_loop.eq_def]
  obtain ⟨⟨next, iter⟩, iterEq, run⟩ := bind_lift_ok run
  rw [iterEq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    dsimp only at run ⊢
    obtain ⟨_, rowEq, run⟩ := bind_lift_ok run
    rw [rowEq, bind_ok]
    obtain ⟨⟨verdict, next⟩, _, insert, run⟩ := bind_body_ok run
    have source := parse.Input.insert_decl_src wf.names wf.nameMap wf.declMap wf.closures legal insert
    rw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases verdict with
    | Err err => exact (MBody.evalWith_lift_ok run).1
    | Ok u =>
      cases u
      obtain ⟨_, pre⟩ := body_prefix _ _ insert
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run)
        (wf.after_insert source) (allReplies_suffix (pre ▸ legal))

/-- Replay the declaration scan over the submitted slice of generated declarations. -/
theorem inductive.declare_src
    {s out : parse.Input} {decls : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, s.env.name_map.deref.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (declMap : ∀ fm, s.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare s decls).eval
      (Twin.Body.Kernel.inductive.declare s decls).entry q = .ok ((r, out), rest)) :
    inductive.declare s decls = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.declare.eq_body] at run
  rw [inductive.declare.eq_def]
  obtain ⟨_, stepEq, run⟩ := body_bind_lift_ok run
  rw [stepEq, bind_ok]
  exact inductive.declare_loop_src names nameMap declMap closures legal run

/-- A legal twin run of `inductive::fresh_universe` gives the source result, preserves the
environment's name backing, and transports `ArenaWF` on `names`. -/
theorem inductive.fresh_universe_src {own : Option InputId} {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    {q rest : Cursor pureSignature}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (hintern : ∀ fm, ev.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, ev.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.fresh_universe ev ps).eval
      (Twin.Body.Kernel.inductive.fresh_universe ev ps).entry q = .ok ((n, ev'), rest)) :
    inductive.fresh_universe ev ps = .ok (n, ev') ∧ nameBacking ev' = nameBacking ev ∧
      (ArenaWF ev.names → ArenaWF ev'.names) := by
  rw [Twin.Body.Kernel.inductive.fresh_universe.eq_body] at run
  unfold inductive.fresh_universe
  obtain ⟨s0, hs0, run⟩ := body_bind_lift_ok run
  obtain ⟨s1, _, lRun, run⟩ := body_bind_ok run
  have hl := inductive.fresh_universe_loop_src hnames legal lRun
  obtain ⟨_, pre⟩ := body_prefix _ _ lRun
  have legal1 := allReplies_suffix (pre ▸ legal)
  obtain ⟨s2, hs2, run⟩ := body_bind_lift_ok run
  obtain ⟨hname, hback⟩ := env.Environment.name_src hnames hkeys hintern hmap legal1 run
  exact ⟨bind_ok_of hs0 (bind_ok_of hl (bind_ok_of hs2 hname)), hback, fun hw => (name_keep hname hw).1⟩

end Leap.Host.Transfer
