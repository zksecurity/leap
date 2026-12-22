module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Transfers for the `nbe.string_schema` sources (45 rows, bottom-up by level). Each is a `keep(a)` row:
the twin body's returning run on a cursor of legal replies becomes the source equation. `matches_schema`
and `supported` are the two that `nbe.Engine.impl.string_expansion_supported` and
`nbe.Engine.string_type` call, so they are wanted early by the `nbe.Engine` rows. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Schema::Syntax::zero` on a cursor of legal replies gives the source equation:
the cast, one `Arena::index` of the level arena, then the `Univ` match. -/
theorem nbe.string_schema.Syntax.zero_src {self : nbe.string_schema.Syntax} {l : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.zero self l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.zero self l).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.zero self l = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.zero at h
  unfold nbe.string_schema.Syntax.zero
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.u.levels i = ok u :=
    arena_index_transfer .Univ hw.base hq hix
  rw [hix', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `Schema::Syntax::bound` on a cursor of legal replies gives the source
equation: the `Terms` deref (which is `ok self.scope`), one `Storage::view_node`, then the `NodeView`
match. The two `ArenaWF` premises are `view_node`'s, on the deref'd store's fields. -/
theorem nbe.string_schema.Syntax.bound_src {self : nbe.string_schema.Syntax} {e i : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.bound self e i).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.bound self e i).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.bound self e i = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.bound at h
  unfold nbe.string_schema.Syntax.bound
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  simp only [hv', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `string_schema::of_list_shape_loop` on a cursor of legal replies gives the source
equation. The twin is a `Body.mutual` that walks `view_node` round a loop, recursing only on the arm that
advances the head, so the proof is the loop recipe with `Body.mutual_spec`. -/
theorem nbe.string_schema.of_list_shape_loop_src {t : term.Terms} {head : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop t head).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop t head).entry q = ok (r, rest)) :
    nbe.string_schema.of_list_shape_loop t head = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF t.scope.packed → ArenaWF t.scope.extra →
        AllReplies (LegalReply pureClosures own) q →
        nbe.string_schema.of_list_shape_loop t head = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : term.Terms × U32) (q : Cursor pureSignature) (w : U32)
        (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra →
            AllReplies (LegalReply pureClosures own) q →
              nbe.string_schema.of_list_shape_loop p.1 p.2 = ok w)) _ ?_ () (t, head) q r rest h
    intro _ ⟨src, hd⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hwe' hq'
    rw [Kernel.nbe.string_schema.of_list_shape_loop.eq_def]
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
    simp only [bind_ok] at ⊢
    dsimp only at hrun
    obtain ⟨a1, ha1, hrun⟩ := bind_lift_ok hrun
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at ha1
    cases Result.ok_injective ha1
    obtain ⟨nv, mid1, hvn, hrun⟩ := bind_body_ok hrun
    have hvn' : scope_backend.Storage.view_node src.scope hd = ok nv :=
      Leap.Host.Transfer.scope_backend.Storage.view_node_src hw' hwe' hq' hvn
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hvn
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    rw [hvn', bind_ok]
    cases nv with
    | Bound _ => exact (MBody.evalWith_lift_ok hrun).1
    | Free _ => exact (MBody.evalWith_lift_ok hrun).1
    | «Sort» _ => exact (MBody.evalWith_lift_ok hrun).1
    | Const _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | App a b => exact (hcall () (src, a) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hwe' hq1
    | Lam _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Pi _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Let _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Proj _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Nat => exact (MBody.evalWith_lift_ok hrun).1
    | Str => exact (MBody.evalWith_lift_ok hrun).1
    | ByteArray => exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hwe hq

/-- Replay the level arena reads of `string_schema::closed_level` on a legal cursor. -/
theorem nbe.string_schema.closed_level_src {t : term.Terms} {l budget : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × U32}
    (hw : ArenaWF t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.closed_level t l budget).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.closed_level t l budget).entry q = ok (r, rest)) :
    nbe.string_schema.closed_level t l budget = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.closed_level.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (ArenaWF t.u.levels → AllReplies (LegalReply pureClosures own) q →
        nbe.string_schema.closed_level t l budget = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : term.Terms × U32 × U32) (q : Cursor pureSignature)
        (out : Bool × U32) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1.u.levels → AllReplies (LegalReply pureClosures own) q →
            nbe.string_schema.closed_level p.1 p.2.1 p.2.2 = ok out))
      _ ?_ () (t, l, budget) q r rest h
    intro _ ⟨src, level, fuel⟩ callCore ih q' out end' run
    have consumedPrefix := member_prefix
      (fun j args start value finish call => (ih j args start value finish call).1) _ _ run
    refine ⟨consumedPrefix, ?_⟩
    intro wf legal
    rw [Kernel.nbe.string_schema.closed_level.eq_def]
    dsimp only at wf run ⊢
    by_cases empty : fuel = 0#u32
    · rw [dite_eq_left empty] at run
      rw [ite_eq_left empty]
      exact (MBody.evalWith_lift_ok run).1
    · rw [dite_eq_right empty] at run
      rw [ite_eq_right empty]
      obtain ⟨fuel', fuelEq, run⟩ := bind_lift_ok run
      obtain ⟨i, indexEq, run⟩ := bind_lift_ok run
      obtain ⟨u, mid, read, run⟩ := bind_body_ok run
      have readEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          level_ast.Univ.Insts.Leap_kernelStoragePageRecord src.u.levels i = ok u :=
        arena_index_transfer .Univ wf.base legal read
      obtain ⟨used, consumed⟩ := body_prefix _ _ read
      have legalMid := allReplies_suffix (consumed ▸ legal)
      simp only [fuelEq, indexEq, readEq, bind_ok]
      cases u with
      | Zero => exact (MBody.evalWith_lift_ok run).1
      | Param _ => exact (MBody.evalWith_lift_ok run).1
      | Succ child =>
        dsimp only at run
        exact (ih () (src, child, fuel') mid out end' (MBody.evalWith_call_ok run)).2 wf legalMid
      | Max a b | IMax a b =>
        dsimp only at run
        obtain ⟨⟨closed, fuelLeft⟩, mid', firstRun, run⟩ := bind_call_ok run
        obtain ⟨⟨used', consumed'⟩, firstEq⟩ := ih () (src, a, fuel') mid _ mid' firstRun
        have legalMid' := allReplies_suffix (consumed' ▸ legalMid)
        have leftEq := firstEq wf legalMid
        change Std.bind (Kernel.nbe.string_schema.closed_level src a fuel') _ = Result.ok out
        rw [leftEq, bind_ok]
        change (if closed = true then Kernel.nbe.string_schema.closed_level src b fuelLeft
          else Result.ok (false, fuelLeft)) = Result.ok out
        by_cases yes : closed = true
        · rw [dite_eq_left yes] at run
          rw [ite_eq_left yes]
          exact (ih () (src, b, fuelLeft) mid' out end' (MBody.evalWith_call_ok run)).2 wf legalMid'
        · rw [dite_eq_right yes] at run
          rw [ite_eq_right yes]
          exact (MBody.evalWith_lift_ok run).1
  exact replay.2 hw hq

/-- Replay the level checks of `string_schema::ground_loop` on a legal cursor. -/
theorem nbe.string_schema.ground_loop_src {t : term.Terms} {budget : U32}
    {ls : smallvec.SmallVec (Std.Array U32 4#usize) U32} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 ⊕ U32}
    (hw : ArenaWF t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.ground_loop t budget ls i).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.ground_loop t budget ls i).entry q = ok (r, rest)) :
    nbe.string_schema.ground_loop t budget ls i = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.ground_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF t.u.levels →
        AllReplies (LegalReply pureClosures own) q →
          nbe.string_schema.ground_loop t budget ls i = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : term.Terms × U32 × smallvec.SmallVec (Std.Array U32 4#usize) U32 × Usize)
        (q : Cursor pureSignature) (w : U32 ⊕ U32) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1.u.levels →
            AllReplies (LegalReply pureClosures own) q →
              nbe.string_schema.ground_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _ ?_ ()
        (t, budget, ls, i) q r rest h
    intro _ ⟨src, bg, lv, ix⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hq'
    rw [Kernel.nbe.string_schema.ground_loop.eq_def]
    dsimp only at hrun ⊢
    obtain ⟨n, hn, hrun⟩ := bind_lift_ok hrun
    rw [hn, bind_ok]
    by_cases hlt : ix < n
    · rw [dite_eq_left hlt] at hrun
      rw [ite_eq_left hlt]
      obtain ⟨el, hel, hrun⟩ := bind_lift_ok hrun
      rw [hel, bind_ok]
      obtain ⟨cl, mid2, hcl, hrun⟩ := bind_body_ok hrun
      obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hcl
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq')
      have hcl' : nbe.string_schema.closed_level src el bg = ok cl :=
        nbe.string_schema.closed_level_src hw' hq' hcl
      rw [hcl', bind_ok]
      change (if cl.1 = true then _ else Result.ok (Sum.inl cl.2)) = Result.ok w'
      by_cases hb : cl.1 = true
      · rw [dite_eq_left hb] at hrun
        rw [ite_eq_left hb]
        obtain ⟨i3, hi3, hrun⟩ := bind_lift_ok hrun
        rw [hi3, bind_ok]
        exact (hcall () (src, cl.2, lv, i3) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hq2
      · rw [dite_eq_right hb] at hrun
        rw [ite_eq_right hb]
        exact (MBody.evalWith_lift_ok hrun).1
    · rw [dite_eq_right hlt] at hrun
      rw [ite_eq_right hlt]
      exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hq

/-- Replay the groundness test through both subterms of an application and the levels of a constant. -/
theorem nbe.string_schema.ground_src {t : term.Terms} {e budget : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × U32}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra) (hwa : ArenaWF t.scope.level_args)
    (hwl : ArenaWF t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.ground t e budget).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.ground t e budget).entry q = ok (r, rest)) :
    nbe.string_schema.ground t e budget = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.ground.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (ArenaWF t.scope.packed → ArenaWF t.scope.extra → ArenaWF t.scope.level_args → ArenaWF t.u.levels →
        AllReplies (LegalReply pureClosures own) q → nbe.string_schema.ground t e budget = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : term.Terms × U32 × U32) (start : Cursor pureSignature)
        (out : Bool × U32) (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra → ArenaWF p.1.scope.level_args →
            ArenaWF p.1.u.levels → AllReplies (LegalReply pureClosures own) start →
              nbe.string_schema.ground p.1 p.2.1 p.2.2 = ok out)) _ ?_ () (t, e, budget) q r rest h
    intro _ ⟨src, node, fuel⟩ callCore ih start out finish run
    refine ⟨member_prefix (fun j x q w mid hs => (ih j x q w mid hs).1) _ _ run, ?_⟩
    intro packed extra args levels legal
    rw [Kernel.nbe.string_schema.ground.eq_def]
    dsimp only at run
    by_cases exhausted : fuel = 0#u32
    · rw [dite_eq_left exhausted] at run
      rw [ite_eq_left exhausted]
      exact (MBody.evalWith_lift_ok run).1
    · rw [dite_eq_right exhausted] at run
      rw [ite_eq_right exhausted]
      obtain ⟨remaining, remainingEq, remainingRun⟩ := bind_lift_ok run
      obtain ⟨storage, storageEq, storageRun⟩ := bind_lift_ok remainingRun
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at storageEq ⊢
      cases Result.ok_injective storageEq
      obtain ⟨view, afterView, viewRun, viewRest⟩ := bind_body_ok storageRun
      have viewEq := Leap.Host.Transfer.scope_backend.Storage.view_node_src packed extra legal viewRun
      obtain ⟨_, viewPrefix⟩ := body_prefix _ _ viewRun
      have legalView := allReplies_suffix (viewPrefix ▸ legal)
      simp only [remainingEq, viewEq, bind_ok]
      cases view with
      | Const _ empty =>
        dsimp only at viewRest
        change (if empty = true then ok (true, remaining) else _) = ok out
        by_cases noArgs : empty = true
        · rw [dite_eq_left noArgs] at viewRest
          rw [ite_eq_left noArgs]
          exact (MBody.evalWith_lift_ok viewRest).1
        · rw [dite_eq_right noArgs] at viewRest
          rw [ite_eq_right noArgs]
          obtain ⟨storage, storageEq, storageRun⟩ := bind_lift_ok viewRest
          unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at storageEq
          cases Result.ok_injective storageEq
          obtain ⟨universeArgs, afterArgs, argsRun, argsRest⟩ := bind_body_ok storageRun
          have argsEq := Leap.Host.Transfer.scope_backend.Storage.const_universe_args_src packed args legalView argsRun
          obtain ⟨_, argsPrefix⟩ := body_prefix _ _ argsRun
          have legalArgs := allReplies_suffix (argsPrefix ▸ legalView)
          obtain ⟨_, _, loopRun, loopRest⟩ := bind_body_ok argsRest
          have loopEq := nbe.string_schema.ground_loop_src levels legalArgs loopRun
          rw [argsEq, bind_ok, loopEq, bind_ok]
          exact (MBody.evalWith_lift_ok loopRest).1
      | App f a =>
        obtain ⟨fResult, afterF, fRun, fRest⟩ := bind_call_ok viewRest
        obtain ⟨⟨_, fPrefix⟩, fSpec⟩ := ih () (src, f, remaining) afterView fResult afterF fRun
        have legalF := allReplies_suffix (fPrefix ▸ legalView)
        have fEq : Kernel.nbe.string_schema.ground src f remaining = ok fResult :=
          fSpec packed extra args levels legalView
        change Std.bind (Kernel.nbe.string_schema.ground src f remaining) _ = ok out
        rw [fEq, bind_ok]
        change (if fResult.1 = true then _ else ok (false, fResult.2)) = ok out
        by_cases fGround : fResult.1 = true
        · rw [dite_eq_left fGround] at fRest
          rw [ite_eq_left fGround]
          exact (ih () (src, a, fResult.2) afterF out finish
            (MBody.evalWith_call_ok fRest)).2 packed extra args levels legalF
        · rw [dite_eq_right fGround] at fRest
          rw [ite_eq_right fGround]
          exact (MBody.evalWith_lift_ok fRest).1
      | Bound _ | Free _ | «Sort» _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ | Nat | Str | ByteArray =>
        exact (MBody.evalWith_lift_ok viewRest).1
  exact replay.2 hw hwe hwa hwl hq

/-- Replay the declaration lookup and groundness test for the list constructor shape. -/
theorem nbe.string_schema.of_list_shape_src {t : term.Terms} {env1 : env.Environment} {decl : env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra) (hwa : ArenaWF t.scope.level_args)
    (hwl : ArenaWF t.u.levels)
    (hfm : ∀ fm, env1.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape t env1 decl).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape t env1 decl).entry q = ok (r, rest)) :
    nbe.string_schema.of_list_shape t env1 decl = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.of_list_shape.eq_body] at h
  unfold nbe.string_schema.of_list_shape
  generalize decl.kind = kind at h ⊢
  cases kind <;> try exact (body_lift_ok h).1
  case Definition value _ =>
    obtain ⟨storage, storageEq, storageRun⟩ := body_bind_lift_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at storageEq ⊢
    cases Result.ok_injective storageEq
    obtain ⟨view, afterView, viewRun, viewRest⟩ := body_bind_ok storageRun
    have viewEq := Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq viewRun
    obtain ⟨_, viewPrefix⟩ := body_prefix _ _ viewRun
    have legalView := allReplies_suffix (viewPrefix ▸ hq)
    simp only [viewEq, bind_ok]
    cases view <;> try exact (body_lift_ok viewRest).1
    case Lam _ body =>
      obtain ⟨head, afterHead, headRun, headRest⟩ := body_bind_ok viewRest
      have headEq := nbe.string_schema.of_list_shape_loop_src hw hwe legalView headRun
      obtain ⟨_, headPrefix⟩ := body_prefix _ _ headRun
      have legalHead := allReplies_suffix (headPrefix ▸ legalView)
      obtain ⟨storage, storageEq, storageRun⟩ := body_bind_lift_ok headRest
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at storageEq
      cases Result.ok_injective storageEq
      obtain ⟨headView, afterHeadView, headViewRun, headViewRest⟩ := body_bind_ok storageRun
      have headViewEq := Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe legalHead headViewRun
      obtain ⟨_, headViewPrefix⟩ := body_prefix _ _ headViewRun
      have legalHeadView := allReplies_suffix (headViewPrefix ▸ legalHead)
      simp only [headEq, headViewEq, bind_ok]
      cases headView <;> try exact (body_lift_ok headViewRest).1
      case Const constant _ =>
        obtain ⟨decls, declsEq, declsRun⟩ := body_bind_lift_ok headViewRest
        unfold env.Environment.impl.decls at declsEq ⊢
        cases Result.ok_injective declsEq
        obtain ⟨constructor, afterMap, mapRun, mapRest⟩ := body_bind_ok declsRun
        have mapEq := mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm legalHeadView mapRun
        obtain ⟨_, mapPrefix⟩ := body_prefix _ _ mapRun
        have legalMap := allReplies_suffix (mapPrefix ▸ legalHeadView)
        simp only [mapEq, bind_ok]
        cases constructor with
        | none => exact (body_lift_ok mapRest).1
        | some constructor =>
          obtain ⟨row, rowEq, rowRun⟩ := body_bind_lift_ok mapRest
          obtain ⟨isCtor, isCtorEq, isCtorRun⟩ := body_bind_lift_ok rowRun
          dsimp only
          rw [rowEq, bind_ok, isCtorEq, bind_ok]
          by_cases constructorKind : isCtor = true
          · rw [dite_eq_left constructorKind] at isCtorRun
            rw [ite_eq_left constructorKind]
            obtain ⟨result, _, groundRun, groundRest⟩ := body_bind_ok isCtorRun
            have groundEq := nbe.string_schema.ground_src hw hwe hwa hwl legalMap groundRun
            rw [groundEq, bind_ok]
            exact (body_lift_ok groundRest).1
          · rw [dite_eq_right constructorKind] at isCtorRun
            rw [ite_eq_right constructorKind]
            exact (body_lift_ok isCtorRun).1

end Leap.Host.Transfer
