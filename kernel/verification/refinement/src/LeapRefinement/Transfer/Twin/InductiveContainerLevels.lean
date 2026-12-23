module

public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.NestedKeyReplay
public import LeapRefinement.Transfer.Twin.ProjectionReplay
public import LeapRefinement.Transfer.Twin.Universe
public import LeapRefinement.Transfer.Twin.UniverseSubstitute

/-! Legal-reply transfers for `inductive::Nested::check_container_levels`. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms

namespace Leap.Host.Transfer

private theorem bind_ok_of {α β : Type} {x : Result α} {a : α} {f : α → Result β} {b : β}
    (hx : x = Result.ok a) (hf : f a = Result.ok b) : Std.bind x f = Result.ok b := by
  rw [hx, bind_ok]; exact hf

private structure ContainerLevelReads (s : parse.Input) : Prop where
  packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.t.scope.packed.base
  extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record s.t.scope.extra.base
  args : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord s.t.scope.level_args.base
  levels : ArenaWF s.t.u.levels
  levelMap : ∀ fm, s.t.u.map.base.deref.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  decls : ∀ fm, s.env.decls.deref.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries
  names : ArenaWF s.env.names

/-- Replay `inductive::Nested::check_container_levels_loop0` across all container-level checks. -/
theorem inductive.Nested.check_container_levels_loop0_src
    {index_levels : Slice U32} {iter : core.slice.iter.Iter (U32 × U32)} {n : inductive.Nested}
    {input out : parse.Input} {result : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record input.t.scope.extra.base)
    (args : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord input.t.scope.level_args.base)
    (levels : ArenaWF input.t.u.levels)
    (levelMap : ∀ fm, input.t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (names : ArenaWF input.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_container_levels_loop0 index_levels iter n input result).eval
      (Twin.Body.Kernel.inductive.Nested.check_container_levels_loop0 index_levels iter n input result).entry q =
        .ok ((r, out), rest)) :
    inductive.Nested.check_container_levels_loop0 index_levels iter n input result = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.Nested.check_container_levels_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : Slice U32 × core.slice.iter.Iter (U32 × U32) × inductive.Nested × parse.Input × U32)
      (cursor : Cursor pureSignature)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)
      (finish : Cursor pureSignature) :=
    let (idxLevels, it, nst, inp, resLvl) := p
    (∃ used, cursor = used ++ finish) ∧
      (ContainerLevelReads inp → AllReplies (LegalReply pureClosures own) cursor →
        inductive.Nested.check_container_levels_loop0 idxLevels it nst inp resLvl = Result.ok res)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (index_levels, iter, n, input, result)
    q (r, out) rest run).2 ⟨packed, extra, args, levels, levelMap, decls, names⟩ legal
  intro _ ⟨idxLevels, it, nst, inp, resLvl⟩ calls ih cursor out0 finish run
  have callPrefix : ∀ j x q0 w0 m0, calls j x q0 = Result.ok (w0, m0) → ∃ used, q0 = used ++ m0 :=
    fun j x q0 w0 m0 h => (ih j x q0 w0 m0 h).1
  refine ⟨member_prefix callPrefix _ _ run, ?_⟩
  intro wf legal0
  dsimp only at run ⊢
  rw [inductive.Nested.check_container_levels_loop0.eq_def]
  obtain ⟨⟨o, it1⟩, hnext, run⟩ := bind_lift_ok run
  refine bind_ok_of hnext ?_
  cases o with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    obtain ⟨aux, occ⟩ := p
    dsimp only at run ⊢
    obtain ⟨head, _, headRun, run⟩ := bind_body_ok run
    have hhead := inductive.Nested.check_container_levels_loop0_loop0_src wf.packed wf.extra legal0 headRun
    obtain ⟨_, preH⟩ := body_prefix _ _ headRun
    have legal1 := allReplies_suffix (preH ▸ legal0)
    obtain ⟨s0, hs0, run⟩ := bind_lift_ok run
    change Result.ok inp.t.scope = Result.ok s0 at hs0
    cases Result.ok_injective hs0
    obtain ⟨nv, _, nvRun, run⟩ := bind_body_ok run
    have hnv := scope_backend.Storage.view_node_flat_src wf.packed wf.extra legal1 nvRun
    obtain ⟨_, preNv⟩ := body_prefix _ _ nvRun
    have legal2 := allReplies_suffix (preNv ▸ legal1)
    refine bind_ok_of hhead (bind_ok_of rfl (bind_ok_of hnv ?_))
    cases nv with
    | Const container empty =>
      dsimp only at run ⊢
      obtain ⟨us, _, usRun, run⟩ := MBody.evalWith_bind_ok run
      have hus : (if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
          else do
            let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t
            scope_backend.Storage.const_universe_args s1 head) = .ok us := by
        by_cases hE : empty = true
        · rw [dite_eq_left hE] at usRun
          rw [ite_eq_left hE]
          exact (MBody.evalWith_lift_ok usRun).1
        · rw [dite_eq_right hE] at usRun
          rw [ite_eq_right hE]
          obtain ⟨s1, hs1, usRun⟩ := bind_lift_ok usRun
          change Result.ok inp.t.scope = Result.ok s1 at hs1
          cases Result.ok_injective hs1
          exact bind_ok_of rfl (scope_backend.Storage.const_universe_args_flat_src wf.packed wf.args legal2
            (MBody.evalWith_ofBody_ok usRun))
      obtain ⟨_, preUs⟩ := member_prefix callPrefix _ _ usRun
      have legal3 := allReplies_suffix (preUs ▸ legal2)
      obtain ⟨rGet, _, getRun, run⟩ := bind_body_ok run
      have hget := env.Environment.get_src wf.decls wf.names legal3 getRun
      obtain ⟨_, preGet⟩ := body_prefix _ _ getRun
      have legal4 := allReplies_suffix (preGet ▸ legal3)
      refine bind_ok_of hus (bind_ok_of hget ?_)
      cases rGet with
      | Err _ => exact (MBody.evalWith_lift_ok run).1
      | Ok val =>
        dsimp only at run ⊢
        cases hk : val.kind with
        | Inductive _ _ _ _ _ _ result1 index _ _ _ _ _ =>
          rw [hk] at run
          dsimp only at run ⊢
          obtain ⟨params, hpar, run⟩ := bind_lift_ok run
          obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
          obtain ⟨⟨level, t⟩, _, sub1Run, run⟩ := bind_body_ok run
          obtain ⟨hsub1, hsc1, hlv1, hlm1⟩ := term.Terms.subst_level_src_with_wf wf.levels wf.levelMap legal4 sub1Run
          obtain ⟨_, preSub1⟩ := body_prefix _ _ sub1Run
          have legal5 := allReplies_suffix (preSub1 ▸ legal4)
          obtain ⟨b, _, leq1Run, run⟩ := bind_body_ok run
          have hleq1 := universe.Terms.level_eq_src hlv1 legal5 leq1Run
          obtain ⟨_, preLeq1⟩ := body_prefix _ _ leq1Run
          have legal6 := allReplies_suffix (preLeq1 ▸ legal5)
          refine bind_ok_of hpar (bind_ok_of hs2 (bind_ok_of hsub1 (bind_ok_of hleq1 ?_)))
          by_cases hb : b = true
          · rw [dite_eq_left hb] at run
            rw [ite_eq_left hb]
            obtain ⟨i0, hi0, run⟩ := bind_lift_ok run
            obtain ⟨⟨o1, _⟩, hpos, run⟩ := bind_lift_ok run
            obtain ⟨r1, hok1, run⟩ := bind_lift_ok run
            refine bind_ok_of hi0 (bind_ok_of hpos (bind_ok_of hok1 ?_))
            cases r1 with
            | Err _ => exact (MBody.evalWith_lift_ok run).1
            | Ok val1 =>
              dsimp only at run ⊢
              obtain ⟨s5, hs5, run⟩ := bind_lift_ok run
              obtain ⟨⟨index1, t1⟩, _, sub2Run, run⟩ := bind_body_ok run
              obtain ⟨hsub2, hsc2, hlv2, hlm2⟩ := term.Terms.subst_level_src_with_wf hlv1 hlm1 legal6 sub2Run
              obtain ⟨_, preSub2⟩ := body_prefix _ _ sub2Run
              have legal7 := allReplies_suffix (preSub2 ▸ legal6)
              obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
              obtain ⟨b1, _, leq2Run, run⟩ := bind_body_ok run
              have hleq2 := universe.Terms.level_eq_src hlv2 legal7 leq2Run
              obtain ⟨_, preLeq2⟩ := body_prefix _ _ leq2Run
              have legal8 := allReplies_suffix (preLeq2 ▸ legal7)
              refine bind_ok_of hs5 (bind_ok_of hsub2 (bind_ok_of hi1 (bind_ok_of hleq2 ?_)))
              by_cases hb1 : b1 = true
              · rw [dite_eq_left hb1] at run
                rw [ite_eq_left hb1]
                have hscEq : t1.scope = inp.t.scope := hsc2.trans hsc1
                have wf1 : ContainerLevelReads { inp with t := t1 } :=
                  ⟨hscEq.symm ▸ wf.packed, hscEq.symm ▸ wf.extra, hscEq.symm ▸ wf.args,
                    hlv2, hlm2, wf.decls, wf.names⟩
                exact (ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 wf1 legal8
              · rw [dite_eq_right hb1] at run
                rw [ite_eq_right hb1]
                exact (MBody.evalWith_lift_ok run).1
          · rw [dite_eq_right hb] at run
            rw [ite_eq_right hb]
            exact (MBody.evalWith_lift_ok run).1
        | _ => rw [hk] at run; exact (MBody.evalWith_lift_ok run).1
    | _ => exact (MBody.evalWith_lift_ok run).1

/-- Replay `inductive::Nested::check_container_levels` on a cursor of legal replies. -/
theorem inductive.Nested.check_container_levels_src
    {self : inductive.Nested} {input out : parse.Input} {result : U32} {index_levels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (packed : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (extra : FlatBaseOK Leap.Host.Generated.PageRecordKind.ArrayU322.record input.t.scope.extra.base)
    (args : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord input.t.scope.level_args.base)
    (levels : ArenaWF input.t.u.levels)
    (levelMap : ∀ fm, input.t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (names : ArenaWF input.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_container_levels self input result index_levels).eval
      (Twin.Body.Kernel.inductive.Nested.check_container_levels self input result index_levels).entry q =
        .ok ((r, out), rest)) :
    self.check_container_levels input result index_levels = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.Nested.check_container_levels.eq_body] at run
  unfold inductive.Nested.check_container_levels
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  rw [hiter, bind_ok]
  exact inductive.Nested.check_container_levels_loop0_src packed extra args levels levelMap decls names legal run

end Leap.Host.Transfer
