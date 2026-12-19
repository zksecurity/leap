module

public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.Term
public import LeapRefinement.Transfer.Twin.VerifiedLevelScope
public import LeapRefinement.Transfer.Twin.NbeView
public import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Transfers for the `nbe.Engine` sources, bottom-up by level. `unknown_decl` is
`Environment::unknown_constant` followed by a site-free `Engine::fail`, so it goes on
`env.Environment.unknown_constant_src`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer arena_index_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Engine::unknown_decl` on a cursor of legal replies gives the source equation. -/
theorem nbe.Engine.unknown_decl_src {self : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Fail × nbe.Engine}
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl self n).entry q = ok (r, rest)) :
    nbe.Engine.unknown_decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl.eq_body] at h
  unfold nbe.Engine.unknown_decl
  obtain ⟨e1, mid, he, h⟩ := body_bind_ok h
  have he' : env.Environment.unknown_constant self.env n = ok e1 :=
    env.Environment.unknown_constant_src hw hq he
  rw [he', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `Engine::positive_under_loop` on a cursor of legal replies gives the source equation.
The loop carries its whole state in the tuple; its only read is `term.Universes::positive` on the store's universes,
and the recursive call is in tail position. -/
theorem nbe.Engine.positive_under_loop_src {s : nbe.Store} {own : Option InputId}
    {params args : Slice U32} {p : U32} {i : Usize}
    {q rest : Cursor pureSignature} {w : Sum Bool Unit}
    (hw : ArenaWF s.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop params args s p i).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop params args s p i).entry q =
      ok (w, rest)) :
    nbe.Engine.positive_under_loop params args s p i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (x : Slice U32 × Slice U32 × nbe.Store × U32 × Usize)
      (q : Cursor pureSignature) (w : Sum Bool Unit) _ => ArenaWF x.2.2.1.u.levels →
      AllReplies (LegalReply pureClosures own) q →
      nbe.Engine.positive_under_loop x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = ok w)
    _ ?_ () (params, args, s, p, i) q w rest h hw hq
  intro _ ⟨params', args', s', p', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [nbe.Engine.positive_under_loop]
  by_cases hi : i' < Slice.len params'
  · replace hrun := (evalWith_dite_pos hi).symm.trans hrun
    simp only [hi, ↓reduceIte]
    obtain ⟨i2, h2, hrun⟩ := bind_lift_ok hrun
    rw [h2, bind_ok]
    by_cases hp : i2 = p'
    · replace hrun := (evalWith_dite_pos hp).symm.trans hrun
      simp only [hp, ↓reduceIte]
      obtain ⟨i3, h3, hrun⟩ := bind_lift_ok hrun
      rw [h3, bind_ok]
      obtain ⟨b, mid2, hpos, hrun⟩ := bind_body_ok hrun
      have hpos' : term.Universes.positive s'.u i3 = ok b :=
        term.Universes.positive_src (self := s'.u) (a := i3) (r := b) hw' hq' hpos
      rw [hpos', bind_ok]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hp).symm.trans hrun
      simp only [hp, ↓reduceIte]
      obtain ⟨i3, h3, hrun⟩ := bind_lift_ok hrun
      rw [h3, bind_ok]
      exact hcall () (params', args', s', p', i3) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq'
  · replace hrun := (evalWith_dite_neg hi).symm.trans hrun
    simp only [hi, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `check_constant`'s first closure on a cursor of legal replies gives the source
equation: it destructures its capture, derefs the slice and reads `term::Universes::level_allowed`. -/
theorem
    nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut_src
    {c : nbe.Engine.check_constant.closure} {args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine.check_constant.closure}
    (hw : ArenaWF c.1.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut c args).entry q =
      ok (r, rest)) :
    nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut.eq_body] at h
  unfold nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut
  obtain ⟨u, v⟩ := c
  change (do
    let allowed ← u.level_allowed args v.deref
    ok (decide (¬allowed = true), (u, v))) = ok r
  obtain ⟨b, mid, hall, h⟩ := body_bind_ok h
  have hall' : term.Universes.level_allowed u args v.deref = ok b :=
    term.Universes.level_allowed_src hw hq hall
  rw [hall', bind_ok]
  exact (body_lift_ok h).1

/-- The same for `check_constant`'s second closure (`closure_1`), which has the identical shape. -/
theorem
    nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut_src
    {c : nbe.Engine.check_constant.closure_1} {args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine.check_constant.closure_1}
    (hw : ArenaWF c.1.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut c args).entry q =
      ok (r, rest)) :
    nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut.eq_body] at h
  unfold nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut
  obtain ⟨u, v⟩ := c
  change (do
    let allowed ← u.level_allowed args v.deref
    ok (decide (¬allowed = true), (u, v))) = ok r
  obtain ⟨b, mid, hall, h⟩ := body_bind_ok h
  have hall' : term.Universes.level_allowed u args v.deref = ok b :=
    term.Universes.level_allowed_src hw hq hall
  rw [hall', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `nbe::mask_slow` on a cursor of legal replies gives the source equation: the twin is the
plain delegation `scope_backend::Storage::mask_at t.scope e`, so it is that transfer. -/
theorem nbe.mask_slow_src {t : term.Terms} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U64}
    (hw : ArenaWF t.scope.packed) (hwm : ArenaWF t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.mask_slow t e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.mask_slow t e).entry q = ok (r, rest)) :
    nbe.mask_slow t e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.mask_slow.eq_body] at h
  unfold nbe.mask_slow
  exact scope_backend.Storage.mask_at_src hw hwm hq h

/-- A returning pure run of `Engine::decl` on a cursor of legal replies gives the source equation: `get_opt` on the
decls map, and `unknown_decl` (which reads the names arena) on its `none` branch. -/
theorem nbe.Engine.decl_src {self : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result env.Decl nbe.Fail × nbe.Engine}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl self n).entry q = ok (r, rest)) :
    nbe.Engine.decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.decl.eq_body] at h
  unfold nbe.Engine.decl
  obtain ⟨a, mid, hgo, h⟩ := body_bind_ok h
  have hgo' : env.Environment.get_opt self.env n = ok a :=
    env.Environment.get_opt_src hfm hq hgo
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hgo
  have hqm : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
  rw [hgo', bind_ok]
  cases a with
  | none =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hud, h⟩ := body_bind_ok h
    have hud' : nbe.Engine.unknown_decl self n = ok b :=
      nbe.Engine.unknown_decl_src hw hqm hud
    rw [hud', bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- A returning pure run of `Engine::subst_root` on a cursor of legal replies gives the source equation: `decl`, then
`View::identity_levels` on the view it carries, with a site-free tail (the `ROOT` case and the table lookups). -/
theorem nbe.Engine.subst_root_src {self : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hl : ArenaWF self.s.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root self n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root self n levels).entry q = ok (r, rest)) :
    nbe.Engine.subst_root self n levels = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root.eq_body] at h
  unfold nbe.Engine.subst_root
  obtain ⟨a, mid, hd, h⟩ := body_bind_ok h
  have hd' : nbe.Engine.decl self n = ok a := nbe.Engine.decl_src hfm hw hq hd
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hd
  have hqm : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
  rw [hd', bind_ok]
  obtain ⟨res, eng⟩ := a
  cases res with
  | Err f =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | Ok d =>
    have heng : eng = self := by
      unfold nbe.Engine.decl at hd'
      obtain ⟨o, _, hd'⟩ := bind_eq_ok hd'
      cases o with
      | some d0 => exact (Prod.mk.inj (Result.ok_injective hd')).2.symm
      | none =>
        obtain ⟨p, _, hd'⟩ := bind_eq_ok hd'
        cases (Prod.mk.inj (Result.ok_injective hd')).1
    cases heng
    change Std.bind (nbe.Engine.view self) _ = Result.ok r
    obtain ⟨v, h1, h⟩ := body_bind_lift_ok h
    have hvs : v.s = self.s := by
      unfold nbe.Engine.view at h1; cases Result.ok_injective h1; rfl
    rw [h1]
    rw [bind_ok]
    dsimp only
    change Std.bind (v.identity_levels d.params.deref levels) _ = Result.ok r
    obtain ⟨il, mid2, hil, h⟩ := body_bind_ok h
    have hil' : nbe.View.identity_levels v d.params.deref levels = ok il :=
      Leap.Host.Transfer.nbe.View.identity_levels_src (hvs ▸ hl) hqm hil
    rw [hil', bind_ok]
    exact (body_lift_ok h).1

/-- Replay positivity under a parameter substitution, following the source's short-circuit branches. -/
theorem nbe.Engine.positive_under_src {self : nbe.Engine} {l : U32} {params args : Slice U32}
    (termsWF : ArenaWF self.t.u.levels) (storeWF : ArenaWF self.s.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under self l params args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under self l params args).entry q = ok (r, rest)) :
    nbe.Engine.positive_under self l params args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (ArenaWF self.t.u.levels → ArenaWF self.s.u.levels → AllReplies (LegalReply pureClosures own) q →
        nbe.Engine.positive_under self l params args = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : nbe.Engine × U32 × Slice U32 × Slice U32)
        (start : Cursor pureSignature) (out : Bool) (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (ArenaWF p.1.t.u.levels → ArenaWF p.1.s.u.levels → AllReplies (LegalReply pureClosures own) start →
            nbe.Engine.positive_under p.1 p.2.1 p.2.2.1 p.2.2.2 = ok out))
      _ ?_ () (self, l, params, args) q r rest h
    intro _ ⟨engine, level, ps, us⟩ callCore ih start out finish run
    refine ⟨member_prefix (fun j x q w mid hs => (ih j x q w mid hs).1) _ _ run, ?_⟩
    intro termsOK storeOK legal
    dsimp only at run termsOK storeOK ⊢
    rw [Kernel.nbe.Engine.positive_under.eq_def]
    obtain ⟨offset, offsetEq, run⟩ := bind_lift_ok run
    obtain ⟨node, afterRead, nodeRun, afterNode⟩ := bind_body_ok run
    have nodeEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        level_ast.Univ.Insts.Leap_kernelStoragePageRecord engine.t.u.levels offset = ok node :=
      arena_index_transfer .Univ termsOK.base legal nodeRun
    obtain ⟨_, readPrefix⟩ := body_prefix _ _ nodeRun
    have legalRead := allReplies_suffix (readPrefix ▸ legal)
    rw [offsetEq, bind_ok, nodeEq, bind_ok]
    cases node with
    | Zero | Succ => exact (MBody.evalWith_lift_ok afterNode).1
    | Param p =>
      dsimp only
      obtain ⟨value, _, loopRun, tailRun⟩ := bind_body_ok afterNode
      have loopEq : nbe.Engine.positive_under_loop ps us engine.s p 0#usize = ok value :=
        nbe.Engine.positive_under_loop_src storeOK legalRead loopRun
      rw [loopEq, bind_ok]
      exact (MBody.evalWith_lift_ok tailRun).1
    | Max left right =>
      dsimp only
      obtain ⟨isPositive, afterLeft, leftRun, tailRun⟩ := bind_call_ok afterNode
      obtain ⟨⟨_, leftPrefix⟩, leftSpec⟩ := ih () (engine, left, ps, us) afterRead _ afterLeft leftRun
      have leftEq : nbe.Engine.positive_under engine left ps us = ok isPositive :=
        leftSpec termsOK storeOK legalRead
      rw [leftEq, bind_ok]
      by_cases positive : isPositive = true
      · rw [ite_eq_left positive]
        exact (MBody.evalWith_lift_ok ((evalWith_dite_pos positive).symm.trans tailRun)).1
      · rw [ite_eq_right positive]
        have rightRun := MBody.evalWith_call_ok ((evalWith_dite_neg positive).symm.trans tailRun)
        exact (ih () (engine, right, ps, us) afterLeft out finish rightRun).2
          termsOK storeOK (allReplies_suffix (leftPrefix ▸ legalRead))
    | IMax _ right =>
      exact (ih () (engine, right, ps, us) afterRead out finish (MBody.evalWith_call_ok afterNode)).2
        termsOK storeOK legalRead
  exact replay.2 termsWF storeWF hq

/-- Replay the arity check and the selected universe positivity test. -/
theorem nbe.Engine.positive_instance_src {self : nbe.Engine} {l : U32}
    {params : Slice U32} {levels : nbe.List}
    (termsWF : ArenaWF self.t.u.levels) (storeWF : ArenaWF self.s.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_instance self l params levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_instance self l params levels).entry q = ok (r, rest)) :
    nbe.Engine.positive_instance self l params levels = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_instance.eq_body] at h
  unfold nbe.Engine.positive_instance
  obtain ⟨view, viewEq, h⟩ := body_bind_lift_ok h
  obtain ⟨levelSlice, sliceEq, h⟩ := body_bind_lift_ok h
  obtain ⟨args, argsEq, h⟩ := body_bind_lift_ok h
  rw [viewEq, bind_ok, sliceEq, bind_ok, argsEq, bind_ok]
  by_cases different : (params.len != args.len) = true
  · rw [ite_eq_left different]
    exact term.Terms.positive_src termsWF hq ((body_dite_pos different).symm.trans h)
  · rw [ite_eq_right different]
    exact nbe.Engine.positive_under_src termsWF storeWF hq ((body_dite_neg different).symm.trans h)

/-- Replay equality of two universe handles, including the comparison-cache writeback. -/
theorem nbe.Engine.level_eq_src {self : nbe.Engine} {a b : U32}
    (wf : ArenaWF self.s.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq self a b).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq self a b).entry q = ok (r, rest)) :
    nbe.Engine.level_eq self a b = ok r :=
  nbe.Engine.level_eq_flat_src wf.base hq h

private theorem levelEqUniverses {engine next : nbe.Engine} {a b : U32} {value : Bool}
    (run : nbe.Engine.level_eq engine a b = ok (value, next)) :
    next.s.u = engine.s.u := by
  unfold nbe.Engine.level_eq at run
  split at run
  · cases Result.ok_injective run
    rfl
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨hit, _, run⟩ := bind_eq_ok run
    cases hit with
    | some =>
      cases Result.ok_injective run
      rfl
    | none =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      rfl

/-- Replay pointwise universe comparison, preserving the store premise when the cache changes. -/
theorem nbe.Engine.levels_eq_loop_src {iter : core.ops.range.Range Usize} {self : nbe.Engine} {a b : nbe.List}
    (wf : ArenaWF self.s.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Sum nbe.Engine nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq_loop iter self a b).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq_loop iter self a b).entry q = ok (r, rest)) :
    nbe.Engine.levels_eq_loop iter self a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.ops.range.Range Usize × nbe.Engine × nbe.List × nbe.List)
      (start : Cursor pureSignature) (out : Sum nbe.Engine nbe.Engine) (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.s.u.levels → AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.levels_eq_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok out)
    _ ?_ () (iter, self, a, b) q r rest h wf hq
  intro _ ⟨range, engine, left, right⟩ callCore ih start out finish run wf legal
  dsimp only at run wf ⊢
  rw [Kernel.nbe.Engine.levels_eq_loop.eq_def]
  obtain ⟨⟨index, nextRange⟩, nextEq, run⟩ := bind_lift_ok run
  rw [nextEq, bind_ok]
  cases index with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some i =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
    obtain ⟨viewLeft, viewLeftEq, run⟩ := bind_lift_ok run
    obtain ⟨leftSlice, leftSliceEq, run⟩ := bind_lift_ok run
    obtain ⟨leftLevel, leftLevelEq, run⟩ := bind_lift_ok run
    obtain ⟨viewRight, viewRightEq, run⟩ := bind_lift_ok run
    obtain ⟨rightSlice, rightSliceEq, run⟩ := bind_lift_ok run
    obtain ⟨rightLevel, rightLevelEq, run⟩ := bind_lift_ok run
    obtain ⟨⟨same, nextEngine⟩, afterCompare, compareRun, tailRun⟩ := bind_body_ok run
    have compareEq : nbe.Engine.level_eq engine leftLevel rightLevel = ok (same, nextEngine) :=
      nbe.Engine.level_eq_src wf legal compareRun
    nth_rw 1 [viewLeftEq]
    rw [bind_ok, leftSliceEq, bind_ok, leftLevelEq, bind_ok,
      viewRightEq, bind_ok, rightSliceEq, bind_ok, rightLevelEq, bind_ok, compareEq, bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at tailRun ⊢
    by_cases equal : same = true
    · rw [ite_eq_left equal]
      obtain ⟨_, comparePrefix⟩ := body_prefix _ _ compareRun
      have nextWF : ArenaWF nextEngine.s.u.levels := by rw [levelEqUniverses compareEq]; exact wf
      exact ih () (nextRange, nextEngine, left, right) afterCompare out finish
        (MBody.evalWith_call_ok ((evalWith_dite_pos equal).symm.trans tailRun))
        nextWF (allReplies_suffix (comparePrefix ▸ legal))
    · rw [ite_eq_right equal]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_neg equal).symm.trans tailRun)).1

/-- Replay list equality, returning the engine from the pointwise comparison. -/
theorem nbe.Engine.levels_eq_src {self : nbe.Engine} {a b : nbe.List}
    (wf : ArenaWF self.s.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq self a b).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq self a b).entry q = ok (r, rest)) :
    nbe.Engine.levels_eq self a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq.eq_body] at h
  unfold nbe.Engine.levels_eq
  obtain ⟨same, sameEq, h⟩ := body_bind_lift_ok h
  rw [sameEq, bind_ok]
  by_cases equal : same = true
  · rw [ite_eq_left equal]
    exact (body_lift_ok ((body_dite_pos equal).symm.trans h)).1
  · rw [ite_eq_right equal]
    replace h := (body_dite_neg equal).symm.trans h
    obtain ⟨viewLeft, viewLeftEq, h⟩ := body_bind_lift_ok h
    obtain ⟨leftSlice, leftSliceEq, h⟩ := body_bind_lift_ok h
    obtain ⟨viewRight, viewRightEq, h⟩ := body_bind_lift_ok h
    obtain ⟨rightSlice, rightSliceEq, h⟩ := body_bind_lift_ok h
    nth_rw 1 [viewLeftEq]
    rw [bind_ok, leftSliceEq, bind_ok, viewRightEq, bind_ok, rightSliceEq, bind_ok]
    dsimp only
    by_cases different : (leftSlice.len != rightSlice.len) = true
    · rw [ite_eq_left different]
      exact (body_lift_ok ((body_dite_pos different).symm.trans h)).1
    · rw [ite_eq_right different]
      replace h := (body_dite_neg different).symm.trans h
      obtain ⟨out, _, loopRun, tailRun⟩ := body_bind_ok h
      have loopEq : nbe.Engine.levels_eq_loop { start := 0#usize, «end» := leftSlice.len } self a b = ok out :=
        nbe.Engine.levels_eq_loop_src wf hq loopRun
      rw [loopEq, bind_ok]
      exact (body_lift_ok tailRun).1

/-- Replay the head comparison, including the universe-list check for two constants of the same name. -/
theorem nbe.Engine.same_head_src {self : nbe.Engine} {x y : nbe.V}
    (wf : ArenaWF self.s.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head self x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head self x y).entry q = ok (r, rest)) :
    nbe.Engine.same_head self x y = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head.eq_body] at h
  unfold nbe.Engine.same_head
  obtain ⟨viewLeft, viewLeftEq, afterLeftView⟩ := body_bind_lift_ok h
  obtain ⟨left, leftEq, afterLeft⟩ := body_bind_lift_ok afterLeftView
  obtain ⟨viewRight, viewRightEq, afterRightView⟩ := body_bind_lift_ok afterLeft
  obtain ⟨right, rightEq, tailRun⟩ := body_bind_lift_ok afterRightView
  nth_rw 1 [viewLeftEq]
  rw [bind_ok, leftEq, bind_ok, viewRightEq, bind_ok, rightEq, bind_ok]
  clear h afterLeftView afterLeft afterRightView viewLeftEq leftEq viewRightEq rightEq
  cases left <;> try exact (body_lift_ok tailRun).1
  case Neutral leftHead _ =>
    cases right <;> try exact (body_lift_ok tailRun).1
    case Neutral rightHead _ =>
      dsimp only at tailRun ⊢
      cases leftHead <;> try exact (body_lift_ok tailRun).1
      case Const leftName leftLevels _ =>
        dsimp only at tailRun ⊢
        cases rightHead <;> try exact (body_lift_ok tailRun).1
        case Const rightName rightLevels _ =>
          dsimp only at tailRun ⊢
          by_cases equal : leftName = rightName
          · rw [ite_eq_left equal]
            exact nbe.Engine.levels_eq_src wf hq ((body_dite_pos equal).symm.trans tailRun)
          · rw [ite_eq_right equal]
            exact (body_lift_ok ((body_dite_neg equal).symm.trans tailRun)).1

/-- Replay declaration lookup and the positivity test on an inductive's result universe. -/
theorem nbe.Engine.never_zero_src {self : nbe.Engine} {n : U32}
    (declsOK : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (namesWF : ArenaWF self.env.names) (levelsWF : ArenaWF self.t.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Bool nbe.Fail × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero self n).entry q = ok (r, rest)) :
    nbe.Engine.never_zero self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero.eq_body] at h
  unfold nbe.Engine.never_zero
  obtain ⟨⟨found, engine⟩, afterDecl, declRun, tailRun⟩ := body_bind_ok h
  have declEq : nbe.Engine.decl self n = ok (found, engine) :=
    nbe.Engine.decl_src declsOK namesWF hq declRun
  rw [declEq, bind_ok]
  cases found with
  | Err => exact (body_lift_ok tailRun).1
  | Ok decl =>
    have engineEq : engine = self := by
      unfold nbe.Engine.decl at declEq
      obtain ⟨choice, _, returned⟩ := bind_eq_ok declEq
      cases choice with
      | none =>
        obtain ⟨⟨_, _⟩, _, failure⟩ := bind_eq_ok returned
        cases Result.ok_injective failure
      | some =>
        exact (Prod.mk.inj (Result.ok_injective returned)).2.symm
    subst engine
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at tailRun ⊢
    generalize decl.kind = kind at tailRun ⊢
    cases kind <;> try exact (body_lift_ok tailRun).1
    case Inductive _ _ _ _ _ _ _ level _ =>
      obtain ⟨positive, _, positiveRun, doneRun⟩ := body_bind_ok tailRun
      obtain ⟨_, declPrefix⟩ := body_prefix _ _ declRun
      have positiveEq : term.Terms.positive self.t level = ok positive :=
        term.Terms.positive_src levelsWF (allReplies_suffix (declPrefix ▸ hq)) positiveRun
      dsimp! (config := {zeta := true, iota := true, proj := true}) only
      rw [positiveEq, bind_ok]
      exact (body_lift_ok doneRun).1
end Leap.Host.Transfer

end
