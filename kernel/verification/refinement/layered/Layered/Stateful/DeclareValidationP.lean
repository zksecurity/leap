import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Terms.Store
import Layered.Check.Unwind
import Layered.Stateful.DeclareSignatureP
import Layered.Stateful.PackedPhys
import Layered.Stateful.DeclareRewindP
import Layered.Stateful.Query
import Layered.Check.BuiltinsValidateFrame

/-! Source replay for signature validation that leaves the term store unchanged. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Check Layered.Stateful

private abbrev ValidationResult := core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms

/-- Replay validation when flags or the row kind skip the expected-type check. -/
theorem builtins.validate_plain_src {rules : limits.Rules} {ev : env.Environment} {t : term.Terms} {ctx : synthetic.Context} {d : env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : ValidationResult}
    (plain : (d.unsafe_ = true ∨ d.partial = true) ∨
      (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque)
    (wf : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.validate rules t ev ctx d).eval
      (Twin.Body.Kernel.builtins.validate rules t ev ctx d).entry q = Result.ok (out, rest)) :
    builtins.validate rules t ev ctx d = Result.ok out := by
  rw [Twin.Body.Kernel.builtins.validate.eq_body] at run
  rw [builtins.validate.eq_def]
  obtain ⟨names, getNames, run⟩ := body_bind_lift_ok run
  have nameEq : ev.names = names := Result.ok_injective getNames
  subst names
  rw [getNames, bind_ok]
  obtain ⟨index, castName, run⟩ := body_bind_lift_ok run
  rw [castName, bind_ok]
  obtain ⟨_, mid, inspect, run⟩ := body_bind_ok run
  erw [arena_index_transfer .ArcStr wf.base legal inspect, bind_ok]
  obtain ⟨_, nameRef, run⟩ := body_bind_lift_ok run
  rw [nameRef, bind_ok]
  obtain ⟨_, quotRun, run⟩ := body_bind_lift_ok run
  rw [quotRun, bind_ok]
  obtain ⟨_, shapeRun, run⟩ := body_bind_lift_ok run
  rw [shapeRun, bind_ok]
  obtain ⟨route, fromShape, run⟩ := body_bind_lift_ok run
  rw [fromShape, bind_ok]
  cases route with
  | inr _ => exact (body_lift_ok run).1
  | inl shape =>
    dsimp only at run ⊢
    by_cases unsafeFlag : d.unsafe_ = true
    · rw [ite_eq_left unsafeFlag]
      exact (body_lift_ok ((body_dite_pos unsafeFlag).symm.trans run)).1
    rw [ite_eq_right unsafeFlag]
    replace run := (body_dite_neg unsafeFlag).symm.trans run
    by_cases partialFlag : d.partial = true
    · rw [ite_eq_left partialFlag]
      exact (body_lift_ok ((body_dite_pos partialFlag).symm.trans run)).1
    rw [ite_eq_right partialFlag]
    replace run := (body_dite_neg partialFlag).symm.trans run
    cases shape with
    | none => exact (body_lift_ok run).1
    | some shape =>
      obtain ⟨arity, kind⟩ := shape
      simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
      by_cases arityMismatch : (d.params.len != arity) = true
      · erw [ite_eq_left arityMismatch]
        exact (body_lift_ok ((body_dite_pos arityMismatch).symm.trans run)).1
      erw [ite_eq_right arityMismatch]
      replace run := (body_dite_neg arityMismatch).symm.trans run
      obtain ⟨step, midStep, before, run⟩ := body_bind_ok run
      have ordinary : (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque := by
        rcases plain with flags | ordinary
        · exact (flags.elim unsafeFlag partialFlag).elim
        · exact ordinary
      rcases ordinary with ⟨_, _, kindEq⟩ | kindEq
      all_goals rw [kindEq] at before ⊢
      all_goals cases kind <;> dsimp only at before ⊢
      all_goals rw [(body_lift_ok before).1, bind_ok]
      all_goals cases step
      all_goals try exact (body_lift_ok run).1
      all_goals
        have impossible := (body_lift_ok before).1
        unwind impossible
        cases Result.ok_injective impossible

/-- Non-computing validation preserves the terms on every returned verdict. -/
theorem builtins.validate_plain_terms {rules : limits.Rules} {ev : env.Environment}
    {t : term.Terms} {ctx : synthetic.Context} {d : env.Decl} {out : ValidationResult}
    (plain : (d.unsafe_ = true ∨ d.partial = true) ∨
      (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque)
    (call : builtins.validate rules t ev ctx d = Result.ok out) :
    out.2 = t := by
  rw [builtins.validate.eq_def] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨route, routeEq, call⟩ := bind_eq_ok call
  cases route with
  | inr out' =>
    cases Result.ok_injective call
    unwind routeEq
    all_goals cases Result.ok_injective routeEq
    all_goals rfl
  | inl shape =>
    dsimp only at call
    by_cases unsafeFlag : d.unsafe_ = true
    · rw [ite_eq_left unsafeFlag] at call
      exact bind5_err_terms call
    rw [ite_eq_right unsafeFlag] at call
    by_cases partialFlag : d.partial = true
    · rw [ite_eq_left partialFlag] at call
      exact bind5_err_terms call
    rw [ite_eq_right partialFlag] at call
    have kind : (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque := by
      rcases plain with flags | kind
      · exact (flags.elim unsafeFlag partialFlag).elim
      · exact kind
    cases shape with
    | none =>
      dsimp only at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · cases Result.ok_injective call
        rfl
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        rfl
    | some p =>
      rcases p with ⟨arity, shape⟩
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      by_cases arityBad : (d.params.len != arity) = true
      · rw [ite_eq_left arityBad] at call
        exact bind5_err_terms call
      · rw [ite_eq_right arityBad] at call
        obtain ⟨s1, hs1, call⟩ := bind_eq_ok call
        have hs1' : ∃ x : ValidationResult, s1 = Sum.inr x ∧ x.2 = t := by
          rcases kind with ⟨_, _, kind⟩ | kind <;> rw [kind] at hs1
          all_goals
            cases shape
            all_goals exact bind5_err_inr hs1
        obtain ⟨x, rfl, terms⟩ := hs1'
        cases Result.ok_injective call
        exact terms

/-- Replay signature validation when the declaration kind or flags skip the expected-type check. -/
theorem parse.validate_signature_noncomputing_src {rules : limits.Rules}
    {ev : env.Environment} {t : term.Terms} {ctx : synthetic.Context} {d : env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : ValidationResult}
    (plain : (d.unsafe_ = true ∨ d.partial = true) ∨
      (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque)
    (wf : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.validate_signature rules t ev ctx d).eval
      (Twin.Body.Kernel.parse.validate_signature rules t ev ctx d).entry q = Result.ok (out, rest)) :
    parse.validate_signature rules t ev ctx d = Result.ok out := by
  rw [Twin.Body.Kernel.parse.validate_signature.eq_body] at run
  rw [parse.validate_signature.eq_def]
  obtain ⟨cp, checkpoint, run⟩ := body_bind_lift_ok run
  rw [checkpoint, bind_ok]
  obtain ⟨⟨verdict, checked⟩, mid, validate, run⟩ := body_bind_ok run
  have source := builtins.validate_plain_src plain wf legal validate
  have same : checked = t := builtins.validate_plain_terms plain source
  subst checked
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, checkpoint, bind_ok]
  obtain ⟨cp', checkpointChecked, run⟩ := body_bind_lift_ok run
  have sameCheckpoint : cp = cp' := Result.ok_injective (checkpoint.symm.trans checkpointChecked)
  subst cp'
  obtain ⟨changed, compare, run⟩ := body_bind_lift_ok run
  have sameCheck :
      core.cmp.PartialEq.ne.trait_default term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint cp cp =
        Result.ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint.eq,
      scope_backend.StorageCheckpoint.Insts.CoreCmpPartialEqStorageCheckpoint.eq, bind_ok]
  have unchanged : false = changed := Result.ok_injective (sameCheck.symm.trans compare)
  subst changed
  rw [sameCheck, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
  exact (body_lift_ok run).1

/-- Replay the signature check and restoration for an installable constant row. -/
theorem parse.validate_signature_constant_src {rules : limits.Rules} {s : parse.Input} {row : env.Decl} {ctx : synthetic.Context}
    {out : ValidationResult} {k : Model.K} {g : Layered.Sim.RepGhost} {ctr : Nat}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr)
    (kind : row.kind = .Axiom ∨ (∃ value hints, row.kind = .Definition value hints) ∨ row.kind = .Opaque)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.validate_signature rules s.t s.env ctx row).eval
      (Twin.Body.Kernel.parse.validate_signature rules s.t s.env ctx row).entry q = Result.ok (out, rest)) :
    parse.validate_signature rules s.t s.env ctx row = Result.ok out := by
  have phys := hrep.2.2.1.core
  rcases kind with axiomKind | plain
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
    refine parse.validate_signature_of_src (builtins.validate_axiom_unpacked_src axiomKind
      phys.keys.tables.1 names decls (TermReplayOK.fromPhys phys)) ?_ legal run
    intro checked rewound cp q rest _ validation legal rewind
    obtain ⟨verdict, validation⟩ := validation
    have grow := Layered.Check.builtins_validate_priv_ext phys.terms.store phys.terms.levels phys.terms.inst validation
    have kept := Layered.Stateful.builtins_validate_backing validation
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, map, _⟩ := kept
    have levels : checked.u.map.base.flat = none :=
      Option.isNone_iff_eq_none.mp (map.trans (Option.isNone_iff_eq_none.mpr (TermReplayOK.fromPhys phys).universeMap))
    exact term.Terms.rewind_unpacked_src grow.1.terms.store levels legal rewind
  · exact parse.validate_signature_noncomputing_src (.inr plain) phys.keys.tables.1 legal run

/-- Replay the signature check and restoration for any row over a packed/flat-backed store. -/
theorem parse.validate_signature_flat_src {rules : limits.Rules} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : ValidationResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ev.names) (nameMap : Layered.Stateful.EvalPollSim.NameMapFlatOK ev)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (terms : TermsPhysOK t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.validate_signature rules t ev ctx row).eval
      (Twin.Body.Kernel.parse.validate_signature rules t ev ctx row).entry q = Result.ok (out, rest)) :
    parse.validate_signature rules t ev ctx row = Result.ok out := by
  refine parse.validate_signature_of_src
    (builtins.validate_flat_src names nameMap declMap terms.store.terms.store terms.levels levelMap)
    ?_ legal run
  intro checked rewound cp q₁ rest₁ _ validation legal₁ rewind
  obtain ⟨_, validation⟩ := validation
  have grow := Layered.Check.builtins_validate_priv_ext terms.store terms.levels terms.inst validation
  have levels' : ∀ fm, checked.u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hf => levelMap fm ((Layered.Session.validate_mapKeep validation).symm.trans hf)
  exact term.Terms.rewind_src grow.1.terms.store levels' legal₁ rewind

/-- The reserved block-row check preserves the neutral term backing on both returned verdicts. -/
theorem builtins.validate_inductive_core_frameP {rules : limits.Rules} {s : parse.Input} {rows : U32 → Option env.Decl}
    {ctx : synthetic.Context} {row : env.Decl} {out : ValidationResult}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (core : RepStoreCore s rows)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.validate rules s.t s.env ctx row).eval
      (Twin.Body.Kernel.builtins.validate rules s.t s.env ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate rules s.t s.env ctx row = Result.ok out ∧ TermsPrivExt s.t out.2 ∧
      Layered.Stateful.TermsBackingKept s.t out.2 := by
  have source := builtins.validate_flat_src core.keys.tables.1 core.nameMap core.declMap
    core.terms.store.terms.store core.terms.levels core.levelMap legal run
  obtain ⟨verdict, checked⟩ := out
  exact ⟨source, builtins_validate_priv_ext core.terms.store core.terms.levels core.terms.inst source,
    builtins_validate_backing source⟩

end Leap.Host.Transfer
