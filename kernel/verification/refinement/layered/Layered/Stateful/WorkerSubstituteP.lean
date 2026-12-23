import Layered.Stateful.DeclareNodeP
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.UniverseSubstitute
import LeapRefinement.Host.Twin.Bodies.L013_1
import LeapRefinement.Host.Twin.Bodies.L014_1
import LeapRefinement.Host.Twin.Bodies.L015_1

/-! Source replay for expression and universe substitutions in the worker. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Layered.Stateful

private theorem verified_level_store_intern_extends
    {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {node : level_ast.Univ} {r : Option U32}
    (hw : ArenaWF source)
    (h : verified_level_store.intern source hints node = Result.ok (r, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.intern at h
  obtain ⟨length, hl, h⟩ := bind_eq_ok h
  have hlen' := arena_len_of_bounded hw.bounded hl
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  have hpush_branch :
      ((if length = core.num.Usize.MAX then Result.ok (none, source, hints)
        else do
          let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
          if length > i then Result.ok (none, source, hints)
          else do
            let index ← lift (UScalar.cast .U32 length)
            let source1 ← verified_arena.Arena.push source node
            let hints1 ← verified_interner.Interner.insert
              level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
              level_ast.Univ.Insts.Leap_kernelStorageStableHash
              level_ast.Univ.Insts.CoreCloneClone
              PairUnivU32.Insts.Leap_kernelStoragePageRecord hints node index
            Result.ok (some index, source1, hints1)) :
        Result (Option U32 × verified_arena.Arena level_ast.Univ × verified_interner.Interner level_ast.Univ U32)) =
      Result.ok (r, source', hints') →
      ArenaWF source' ∧ ArenaExtends source source' := by
    intro hp
    by_cases hm : length = core.num.Usize.MAX
    · rw [ite_eq_left hm] at hp
      cases Result.ok_injective hp
      exact ⟨hw, ArenaExtends.refl _⟩
    · rw [ite_eq_right hm] at hp
      obtain ⟨i, _, hp⟩ := bind_eq_ok hp
      by_cases hg : length > i
      · rw [ite_eq_left hg] at hp
        cases Result.ok_injective hp
        exact ⟨hw, ArenaExtends.refl _⟩
      · rw [ite_eq_right hg] at hp
        obtain ⟨_, _, hp⟩ := bind_eq_ok hp
        obtain ⟨source1, hpush, hp⟩ := bind_eq_ok hp
        obtain ⟨_, _, hp⟩ := bind_eq_ok hp
        cases Result.ok_injective hp
        have hlt : arenaLen source < Usize.max := by
          rw [← hlen']
          have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
          have hle : length.val ≤ Usize.max := by scalar_tac
          have hne : length.val ≠ Usize.max := fun heq =>
            hm (UScalar.eq_of_val_eq (heq.trans hmax.symm))
          omega
        have hres := arena_push_wf hw hlt hpush
        exact ⟨hres.1, hres.2.1⟩
  by_cases hc : b = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ =>
        simp only at h
        exact hpush_branch h
      | inr _ => simp at hs
    | some _ =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ =>
        simp only at h
        exact hpush_branch h
      | inr v =>
        simp only at h
        cases Result.ok_injective h
        have hv : source' = source := by
          simp only [lift, bind_ok] at hs
          obtain ⟨o1, -, hs⟩ := bind_eq_ok hs
          cases o1 with
          | none => simp at hs
          | some old =>
            simp only [Aeneas.Std.bind_assoc] at hs
            obtain ⟨b1, -, hs⟩ := bind_eq_ok hs
            by_cases hb1 : b1 = true
            · simp only [hb1, ↓reduceIte, bind_ok] at hs
              cases Result.ok_injective hs
              rfl
            · simp [hb1] at hs
        subst hv
        exact ⟨hw, ArenaExtends.refl _⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨hw, ArenaExtends.refl _⟩

private theorem make_max_extends {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b : U32} {o : Option U32} (hw : ArenaWF source)
    (h : verified_level_store.make_max source hints a b = Result.ok (o, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.make_max at h
  repeat' split at h
  all_goals first
    | exact verified_level_store_intern_extends hw h
    | (cases Result.ok_injective h; exact ⟨hw, ArenaExtends.refl _⟩)

theorem _root_.Layered.Stateful.EvalPollSim.universes_max_extends
    {u u' : term.Universes} {a b r : U32} (hw : ArenaWF u.levels)
    (h : term.Universes.max u a b = Result.ok (r, u')) : ArenaExtends u.levels u'.levels := by
  unfold term.Universes.max at h
  obtain ⟨⟨o, src', hnt'⟩, hmx, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (make_max_extends hw hmx).2

private theorem make_imax_extends {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b : U32} {o : Option U32} (hw : ArenaWF source)
    (h : verified_level_store.make_imax source hints a b = Result.ok (o, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.make_imax at h
  repeat' split at h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨hw, ArenaExtends.refl _⟩)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h
       repeat' split at h
       all_goals first
         | exact verified_level_store_intern_extends hw h
         | exact make_max_extends hw h)

private theorem verified_level_subst_substitute_extends
    {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {index : U32} {params args : Slice U32} {o : Option U32}
    (hw : ArenaWF source)
    (h : verified_level_subst.substitute source hints index params args =
      Result.ok (o, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  have hgen : ∀ source hints index o source' hints',
      ArenaWF source →
      verified_level_subst.substitute source hints index params args =
        Result.ok (o, source', hints') →
      ArenaWF source' ∧ ArenaExtends source source' := by
    partial_induct verified_level_subst.substitute
    intro f ih source hints index o source' hints' hw h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨node, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hs_ext :
        (∀ v, s = Sum.inr v → ArenaWF v.2.1 ∧ ArenaExtends source v.2.1) ∧
        (∀ t, s = Sum.inl t → ArenaWF source) := by
      cases node with
      | Zero =>
        cases Result.ok_injective hs
        exact ⟨fun _ hv => by cases hv; exact ⟨hw, ArenaExtends.refl _⟩, fun _ ht => by cases ht⟩
      | Param _ =>
        obtain ⟨res, _, hs⟩ := bind_eq_ok hs
        cases res with
        | none =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact ⟨hw, ArenaExtends.refl _⟩, fun _ ht => by cases ht⟩
        | some _ =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact ⟨hw, ArenaExtends.refl _⟩, fun _ ht => by cases ht⟩
      | Succ child =>
        obtain ⟨⟨o1, src1, hnt1⟩, hsub, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        have h1 := ih source hints child o1 src1 hnt1 hw hsub
        cases o1 with
        | none =>
          cases Result.ok_injective hs
          exact ⟨fun _ hv => by cases hv; exact h1, fun _ ht => by cases ht⟩
        | some a =>
          obtain ⟨⟨res, src2, hnt2⟩, hint, hs⟩ := bind_eq_ok hs
          simp only [Aeneas.Std.uncurry_apply_pair] at hs
          cases Result.ok_injective hs
          have h2 := verified_level_store_intern_extends h1.1 hint
          exact ⟨fun _ hv => by cases hv; exact ⟨h2.1, h1.2.trans h2.2⟩, fun _ ht => by cases ht⟩
      | Max _ _ =>
        cases Result.ok_injective hs
        exact ⟨(fun _ hv => by cases hv), fun _ _ => hw⟩
      | IMax _ _ =>
        cases Result.ok_injective hs
        exact ⟨(fun _ hv => by cases hv), fun _ _ => hw⟩
    cases s with
    | inr v =>
      cases Result.ok_injective h
      exact hs_ext.1 _ rfl
    | inl t =>
      obtain ⟨node1, left, right⟩ := t
      obtain ⟨⟨o1, src1, hnt1⟩, hsub1, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h1 := ih source hints left o1 src1 hnt1 hw hsub1
      cases o1 with
      | none =>
        cases Result.ok_injective h
        exact h1
      | some a =>
        obtain ⟨⟨o2, src2, hnt2⟩, hsub2, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have h2 := ih src1 hnt1 right o2 src2 hnt2 h1.1 hsub2
        cases o2 with
        | none =>
          cases Result.ok_injective h
          exact ⟨h2.1, h1.2.trans h2.2⟩
        | some b =>
          dsimp only at h
          cases node1 with
          | Max _ _ =>
            have h3 := make_max_extends h2.1 h
            exact ⟨h3.1, h1.2.trans (h2.2.trans h3.2)⟩
          | IMax _ _ =>
            have h3 := make_imax_extends h2.1 h
            exact ⟨h3.1, h1.2.trans (h2.2.trans h3.2)⟩
          | _ =>
            have h3 := make_imax_extends h2.1 h
            exact ⟨h3.1, h1.2.trans (h2.2.trans h3.2)⟩
  exact hgen source hints index o source' hints' hw h

private theorem terms_subst_level_extends {t t' : term.Terms} {l r : U32} {ps us : Slice U32}
    (hw : ArenaWF t.u.levels)
    (h : term.Terms.subst_level t l ps us = Result.ok (r, t')) :
    ArenaExtends t.u.levels t'.u.levels := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨r1, u1⟩, hsub, hret⟩ := bind_eq_ok h
  cases Result.ok_injective hret
  unfold term.Universes.subst_level at hsub
  dsimp only at hsub
  split at hsub
  · obtain ⟨⟨o, src', hnt'⟩, hs, hsub⟩ := bind_eq_ok hsub
    obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
    cases Result.ok_injective hsub
    exact (verified_level_subst_substitute_extends hw hs).2
  · obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
    exact absurd hsub (by simp)

private abbrev LevelHintsOK (t : term.Terms) : Prop :=
  ∀ fm, t.u.map.base.deref.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev UniverseReplayOK (t : term.Terms) : Prop :=
  ArenaWF t.u.levels ∧ LevelHintsOK t

private theorem term.Terms.instantiate_levels.subst_levels_loop_src_with_wf
    {ps us : Slice U32} {iter : core.slice.iter.Iter U32} {t : term.Terms}
    {out : alloc.vec.Vec U32} {r : term.Terms × alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = Result.ok r ∧
      r.1.scope = t.scope ∧ UniverseReplayOK r.1 ∧ ArenaExtends t.u.levels r.1.u.levels := by
  have wf : UniverseReplayOK t := ⟨levels, levelMap⟩
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter U32 × term.Terms × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (r : term.Terms × alloc.vec.Vec U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (UniverseReplayOK p.2.2.2.1 → AllReplies (LegalReply pureClosures own) start →
        term.Terms.instantiate_levels.subst_levels_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = Result.ok r ∧
          r.1.scope = p.2.2.2.1.scope ∧ UniverseReplayOK r.1 ∧ ArenaExtends p.2.2.2.1.u.levels r.1.u.levels)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (ps, us, iter, t, out) q r rest run).2 wf legal
  intro _ ⟨ps, us, iter, t, out⟩ calls ih start value finish run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [term.Terms.instantiate_levels.subst_levels_loop.eq_def]
  obtain ⟨⟨current, iter'⟩, next, run⟩ := bind_lift_ok run
  rw [next, bind_ok]
  cases current with
  | none =>
    have result := (MBody.evalWith_lift_ok run).1
    refine ⟨result, ?_⟩
    cases Result.ok_injective result
    exact ⟨rfl, wf, ArenaExtends.refl _⟩
  | some l =>
    obtain ⟨⟨i, t'⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨source, scope, wf'⟩ := term.Terms.subst_level_src_with_wf wf.1 wf.2 legal step
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    obtain ⟨out', pushed, run⟩ := bind_lift_ok run
    dsimp only at source pushed ⊢
    change (do
      let (i, t') ← t.subst_level l ps us
      let out' ← out.push i
      term.Terms.instantiate_levels.subst_levels_loop ps us iter' t' out') = Result.ok value ∧ _
    rw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [pushed, bind_ok]
    have ext1 : ArenaExtends t.u.levels t'.u.levels := terms_subst_level_extends wf.1 source
    obtain ⟨source, resultScope, resultWF, ext2⟩ :=
      (ih () (ps, us, iter', t', out') mid _ finish (MBody.evalWith_call_ok run)).2
        wf' (allReplies_suffix (pre ▸ legal))
    exact ⟨source, resultScope.trans scope, resultWF, ext1.trans ext2⟩

private theorem term.Terms.instantiate_levels.subst_levels_src_with_wf
    {t : term.Terms} {ls ps us : Slice U32} {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t ls ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t ls ps us).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r ∧ r.2.scope = t.scope ∧
      UniverseReplayOK r.2 ∧ ArenaExtends t.u.levels r.2.u.levels := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels.eq_body] at run
  unfold term.Terms.instantiate_levels.subst_levels
  obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t', out⟩, _, loop, finish⟩ := body_bind_ok run
  obtain ⟨source, scope, resultWF, resultExt⟩ :=
    term.Terms.instantiate_levels.subst_levels_loop_src_with_wf levels levelMap legal loop
  rw [iter, bind_ok, source, bind_ok]
  have result := (body_lift_ok finish).1
  refine ⟨result, ?_⟩
  obtain ⟨ua, _, result⟩ := bind_eq_ok result
  cases Result.ok_injective result
  exact ⟨scope, resultWF, resultExt⟩

private abbrev InstantiationWF (t₀ t : term.Terms) : Prop :=
  TermStoreWF t.scope ∧ TermArenasExtend t₀.scope t.scope ∧
    UniverseReplayOK t ∧ ArenaExtends t₀.u.levels t.u.levels

private abbrev InstantiateCache :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev InstantiateResult := U32 × term.Terms × InstantiateCache

private abbrev InstantiateSelection := (term.Terms × InstantiateCache × expr_ast.Node) ⊕ InstantiateResult

private def instantiateSelectionWF (t₀ : term.Terms) : InstantiateSelection → Prop
  | .inl (t, _, _) => InstantiationWF t₀ t
  | .inr p => InstantiationWF t₀ p.2.1

private theorem substitute_bind {A B : Type} {first : Result A} {next : A → Result B}
    {a : A} {b : B} {P : A → Prop} {Q : B → Prop}
    (source : first = Result.ok a ∧ P a)
    (finish : P a → next a = Result.ok b ∧ Q b) :
    Std.bind first next = Result.ok b ∧ Q b := by
  rw [source.1, bind_ok]
  exact finish source.2

private theorem InstantiationWF.of_scope_eq {t₀ t t' : term.Terms} (wf : InstantiationWF t₀ t)
    (scope : t'.scope = t.scope) (levels : UniverseReplayOK t')
    (ext : ArenaExtends t.u.levels t'.u.levels) : InstantiationWF t₀ t' :=
  ⟨scope.symm ▸ wf.1, scope.symm ▸ wf.2.1, levels, wf.2.2.2.trans ext⟩

private theorem InstantiationWF.node {t₀ t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (wf : InstantiationWF t₀ t) (run : t.node node = Result.ok (out, t')) : InstantiationWF t₀ t' := by
  obtain ⟨u, post⟩ := Layered.Terms.terms_node_spec wf.1 run
  exact ⟨post.1, wf.2.1.trans post.2.1,
    by simpa [UniverseReplayOK, LevelHintsOK, u] using wf.2.2.1,
    by rw [u]; exact wf.2.2.2⟩

set_option hygiene false in
local macro "instantiate_child " value:ident : tactic => `(tactic| (
  obtain ⟨⟨$value, _, _⟩, mid, child, step⟩ := bind_call_ok step
  obtain ⟨⟨_, pre⟩, replay⟩ := ih () _ _ _ _ child
  obtain ⟨source, childWF⟩ := replay wf stepLegal
  dsimp only at source
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at step ⊢
  replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
  replace wf := childWF
))

-- Agreement follows the node-view dispatch and carries the updated store through each child.
private theorem term.Terms.instantiate_levels.go_src_with_wf
    {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstantiateCache}
    {r : InstantiateResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.go t e ps us cache = Result.ok r ∧ InstantiationWF t r.2.1 := by
  have wf : InstantiationWF t t := ⟨terms, TermArenasExtend.refl _, ⟨levels, levelMap⟩, ArenaExtends.refl _⟩
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.go.eq_body] at run
  let spec (_ : Unit) (p : term.Terms × U32 × Slice U32 × Slice U32 × InstantiateCache)
      (start : Cursor pureSignature) (r : InstantiateResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (InstantiationWF t p.1 → AllReplies (LegalReply pureClosures own) start →
        term.Terms.instantiate_levels.go p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = Result.ok r ∧
          InstantiationWF t r.2.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (t, e, ps, us, cache) q r rest run).2 wf legal
  intro _ ⟨t₁, e, ps, us, cache⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [term.Terms.instantiate_levels.go.eq_def]
  obtain ⟨s, deref, run⟩ := bind_lift_ok run
  change Result.ok t₁.scope = Result.ok s at deref
  cases Result.ok_injective deref
  obtain ⟨poly, mid, isPoly, run⟩ := bind_body_ok run
  rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t₁ = Result.ok t₁.scope from rfl, bind_ok,
    scope_backend.Storage.polymorphic_at_src wf.1.packed legal isPoly, bind_ok]
  by_cases polyYes : poly = true
  · rw [ite_eq_left polyYes]
    replace run := (evalWith_dite_pos polyYes).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ isPoly
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    rw [lookup, bind_ok]
    cases cached with
    | some index =>
      have result := (MBody.evalWith_lift_ok run).1
      refine ⟨result, ?_⟩
      cases Result.ok_injective result
      exact wf
    | none =>
      dsimp only at run ⊢
      obtain ⟨s, deref, run⟩ := bind_lift_ok run
      change Result.ok t₁.scope = Result.ok s at deref
      cases Result.ok_injective deref
      simp only [bind_ok]
      obtain ⟨node, mid, read, run⟩ := bind_body_ok run
      rw [scope_backend.Storage.view_node_src wf.1.packed wf.1.extra legal read, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨selection, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
      have stepLegal := legal
      replace legal := allReplies_suffix (pre ▸ legal)
      refine substitute_bind (a := selection) (P := instantiateSelectionWF t)
        (Q := fun p : InstantiateResult => InstantiationWF t p.2.1) ?_ ?_
      · cases node
        all_goals dsimp only at step ⊢
        all_goals try
          (have result := (MBody.evalWith_lift_ok step).1
           refine ⟨result, ?_⟩
           cases Result.ok_injective result
           exact wf)
        case «Sort» l =>
          obtain ⟨⟨_, t'⟩, _, call, step⟩ := bind_body_ok step
          obtain ⟨source, scope, levels⟩ :=
            term.Terms.subst_level_src_with_wf wf.2.2.1.1 wf.2.2.1.2 stepLegal call
          rw [source, bind_ok]
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf.of_scope_eq scope levels (terms_subst_level_extends wf.2.2.1.1 source)
        case Const n empty =>
          obtain ⟨⟨t', ls⟩, mid, arguments, step⟩ := MBody.evalWith_bind_ok step
          refine substitute_bind (a := (t', ls)) (P := fun p => InstantiationWF t p.1) ?_ ?_
          · by_cases isEmpty : empty = true
            · rw [ite_eq_left isEmpty]
              replace arguments := (evalWith_dite_pos isEmpty).symm.trans arguments
              have result := (MBody.evalWith_lift_ok arguments).1
              refine ⟨result, ?_⟩
              obtain ⟨_, _, out⟩ := bind_eq_ok result
              cases Result.ok_injective out
              exact wf
            · rw [ite_eq_right isEmpty]
              replace arguments := (evalWith_dite_neg isEmpty).symm.trans arguments
              obtain ⟨s, deref, arguments⟩ := bind_lift_ok arguments
              change Result.ok t₁.scope = Result.ok s at deref
              cases Result.ok_injective deref
              obtain ⟨args, mid, read, arguments⟩ := bind_body_ok arguments
              rw [scope_backend.Storage.const_universe_args_src wf.1.packed wf.1.level_args stepLegal read, bind_ok]
              obtain ⟨_, pre⟩ := body_prefix _ _ read
              replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
              obtain ⟨_, slice, arguments⟩ := bind_lift_ok arguments
              rw [slice, bind_ok]
              obtain ⟨⟨_, _⟩, _, substRun, arguments⟩ := bind_body_ok arguments
              obtain ⟨source, scope, levels, extL⟩ :=
                term.Terms.instantiate_levels.subst_levels_src_with_wf wf.2.2.1.1 wf.2.2.1.2 stepLegal substRun
              rw [source, bind_ok]
              have result := (MBody.evalWith_lift_ok arguments).1
              refine ⟨result, ?_⟩
              cases Result.ok_injective result
              exact wf.of_scope_eq scope levels extL
          · intro wf
            have result := (MBody.evalWith_lift_ok step).1
            refine ⟨result, ?_⟩
            cases Result.ok_injective result
            exact wf
        case App | Lam | Pi =>
          instantiate_child lhs
          instantiate_child rhs
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        case Let =>
          instantiate_child domain
          instantiate_child val
          instantiate_child body
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        case Proj =>
          instantiate_child arg
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
      · intro wf
        cases selection with
        | inr saved =>
          have result := (MBody.evalWith_lift_ok run).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        | inl selected =>
          obtain ⟨termStore, cache, node⟩ := selected
          dsimp only [instantiateSelectionWF] at wf
          dsimp only at run ⊢
          obtain ⟨s, deref, run⟩ := bind_lift_ok run
          change Result.ok termStore.scope = Result.ok s at deref
          cases Result.ok_injective deref
          simp only [Aeneas.Std.uncurry_apply_pair]
          rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref termStore = Result.ok termStore.scope from rfl,
            bind_ok]
          obtain ⟨same, mid, compare, run⟩ := bind_body_ok run
          rw [scope_backend.Storage.same_node_src wf.1.packed.base wf.1.extra.base wf.1.level_args.base
            wf.1.nats.base wf.1.strs.base wf.1.byte_arrays.base legal compare, bind_ok]
          by_cases equal : same = true
          · rw [ite_eq_left equal]
            replace run := (evalWith_dite_pos equal).symm.trans run
            have result := (MBody.evalWith_lift_ok run).1
            refine ⟨result, ?_⟩
            obtain ⟨_, _, result⟩ := bind_eq_ok result
            cases Result.ok_injective result
            exact wf
          · rw [ite_eq_right equal]
            replace run := (evalWith_dite_neg equal).symm.trans run
            obtain ⟨_, pre⟩ := body_prefix _ _ compare
            obtain ⟨⟨_, _⟩, _, made, run⟩ := bind_body_ok run
            have source := term.Terms.node_src wf.1 wf.2.2.1.1
              (allReplies_suffix (pre ▸ legal)) made
            rw [source, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            have result := (MBody.evalWith_lift_ok run).1
            refine ⟨result, ?_⟩
            obtain ⟨_, _, result⟩ := bind_eq_ok result
            cases Result.ok_injective result
            exact wf.node source
  · rw [ite_eq_right polyYes]
    replace run := (evalWith_dite_neg polyYes).symm.trans run
    have result := (MBody.evalWith_lift_ok run).1
    refine ⟨result, ?_⟩
    cases Result.ok_injective result
    exact wf

set_option hygiene false in
local macro "instantiate_cache_finish" : tactic => `(tactic| (
  repeat' (obtain ⟨_, stepSource, run⟩ := body_bind_lift_ok run
           rw [stepSource, bind_ok]
           try simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢)
  obtain ⟨⟨_, _, _⟩, _, go, run⟩ := body_bind_ok run
  obtain ⟨source, postWF⟩ := term.Terms.instantiate_levels.go_src_with_wf (run := go)
    (legal := legal) (terms := by exact terms) (levels := by exact levels) (levelMap := by exact levelMap)
  erw [source, bind_ok]
  have fin := (body_lift_ok run).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact ⟨postWF.1, postWF.2.1, postWF.2.2.1.1, postWF.2.2.1.2, postWF.2.2.2⟩
))

/-- A returning universe instantiation over mapped arenas agrees with the source call and preserves
term-store well-formedness, universe well-formedness, and arena extension. -/
theorem term.Terms.instantiate_levels_src
    {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).entry q = Result.ok (r, rest)) :
    t.instantiate_levels e ps us = Result.ok r ∧
      TermStoreWF r.2.scope ∧ TermArenasExtend t.scope r.2.scope ∧
      ArenaWF r.2.u.levels ∧
      (∀ fm, r.2.u.map.base.deref.flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
      ArenaExtends t.u.levels r.2.u.levels := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.eq_body] at run
  unfold term.Terms.instantiate_levels
  obtain ⟨empty, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  by_cases noParams : empty = true
  · rw [ite_eq_left noParams]
    have fin := (body_lift_ok ((body_dite_pos noParams).symm.trans run)).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact ⟨terms, TermArenasExtend.refl _, levels, levelMap, ArenaExtends.refl _⟩
  · rw [ite_eq_right noParams]
    replace run := (body_dite_neg noParams).symm.trans run
    obtain ⟨s, deref, run⟩ := body_bind_lift_ok run
    change Result.ok t.scope = Result.ok s at deref
    cases Result.ok_injective deref
    rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok]
    obtain ⟨poly, mid, read, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.polymorphic_at_src terms.packed legal read, bind_ok]
    by_cases isPoly : poly = true
    · rw [ite_eq_left isPoly]
      replace run := (body_dite_pos isPoly).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨identical, mid, check, run⟩ := body_bind_ok run
      rw [verified_level_subst.identity_src levels.base legal check, bind_ok]
      by_cases identity : identical = true
      · rw [ite_eq_left identity]
        have fin := (body_lift_ok ((body_dite_pos identity).symm.trans run)).1
        refine ⟨fin, ?_⟩
        cases Result.ok_injective fin
        exact ⟨terms, TermArenasExtend.refl _, levels, levelMap, ArenaExtends.refl _⟩
      · rw [ite_eq_right identity]
        replace run := (body_dite_neg identity).symm.trans run
        obtain ⟨_, pre⟩ := body_prefix _ _ check
        replace legal := allReplies_suffix (pre ▸ legal)
        obtain ⟨⟨memo, emptyMemo⟩, take, run⟩ := body_bind_lift_ok run
        rw [take, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨newParams, compare, run⟩ := body_bind_lift_ok run
        erw [compare, bind_ok]
        by_cases paramsChanged : newParams = true
        · rw [ite_eq_left paramsChanged]
          replace run := (body_dite_pos paramsChanged).symm.trans run
          instantiate_cache_finish
        · rw [ite_eq_right paramsChanged]
          replace run := (body_dite_neg paramsChanged).symm.trans run
          obtain ⟨newLevels, compare, run⟩ := body_bind_lift_ok run
          erw [compare, bind_ok]
          by_cases levelsChanged : newLevels = true
          · rw [ite_eq_left levelsChanged]
            replace run := (body_dite_pos levelsChanged).symm.trans run
            instantiate_cache_finish
          · rw [ite_eq_right levelsChanged]
            replace run := (body_dite_neg levelsChanged).symm.trans run
            instantiate_cache_finish
    · rw [ite_eq_right isPoly]
      have fin := (body_lift_ok ((body_dite_neg isPoly).symm.trans run)).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin
      exact ⟨terms, TermArenasExtend.refl _, levels, levelMap, ArenaExtends.refl _⟩

section ScopeSubstitution

open Layered.Terms
local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

private abbrev ScopeReplayOK (s₀ s : scope_backend.Storage) : Prop :=
  TermStoreWF s ∧ TermArenasExtend s₀ s

private abbrev ScopeResult := Option U32 × scope_backend.Storage
private abbrev ScopeSelection := (scope_backend.Storage × scope_store.Shape) ⊕ ScopeResult

private def ScopeSelectionOK (s₀ : scope_backend.Storage) : ScopeSelection → Prop
  | .inl p => ScopeReplayOK s₀ p.1
  | .inr p => ScopeReplayOK s₀ p.2

private theorem scope_intern_wf {s₀ s s' : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32} (wf : ScopeReplayOK s₀ s)
    (source : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok (out, s')) :
    ScopeReplayOK s₀ s' := by
  have hwfExt := scope_intern_storeWF wf.1 source
  exact ⟨hwfExt.1, wf.2.trans hwfExt.2⟩

set_option hygiene false in
local macro "scope_return " step:ident : tactic => `(tactic| (
  have result := (MBody.evalWith_lift_ok $step).1
  refine ⟨result, ?_⟩
  cases Result.ok_injective result
  exact wf
))

set_option hygiene false in
local macro "scope_child " result:ident : tactic => `(tactic| (
  obtain ⟨⟨$result, _⟩, mid, child, step⟩ := bind_call_ok step
  obtain ⟨⟨_, pre⟩, replay⟩ := ih () _ _ _ _ child
  obtain ⟨source, childWF⟩ := replay wf stepLegal
  dsimp only at source
  rw [source]
  simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at step ⊢
  replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
  replace wf := childWF
))

set_option hygiene false in
local macro "scope_more" : tactic => `(tactic| (
  scope_child childResult
  cases childResult
  on_goal 1 => scope_return step
))

set_option hygiene false in
local macro "scope_enter_binder" : tactic => `(tactic| (
  obtain ⟨increased, arity, step⟩ := bind_lift_ok step
  rw [arity, bind_ok]
  cases increased
  on_goal 1 => scope_return step
))

set_option hygiene false in
local macro "scope_structural_cases" : tactic => `(tactic| (
  case Rigid =>
    scope_return step
  case App =>
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Bind =>
    scope_enter_binder
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Let =>
    scope_enter_binder
    scope_more
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Proj =>
    scope_child finalResult
    cases finalResult <;> scope_return step
))

set_option hygiene false in
local macro "scope_read_bound" : tactic => `(tactic| (
  obtain ⟨bound, mid, read, run⟩ := bind_body_ok run
  have source : scope_store.Store.bound SI s₁ e = Result.ok bound :=
    scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound_src wf.1.packed.base wf.1.wide_masks.base legal read
  rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨threshold, cast, run⟩ := bind_lift_ok run
  rw [cast, bind_ok]
))

set_option hygiene false in
local macro "scope_read_shape" : tactic => `(tactic| (
  obtain ⟨shape, mid, read, run⟩ := bind_body_ok run
  have direct := scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape_src
    wf.1.packed.base wf.1.extra.base legal read
  have source : scope_store.Store.shape SI s₁ e = Result.ok shape := direct
  first | rw [direct, bind_ok] | rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨selection, mid, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
  have stepLegal := legal
  replace legal := allReplies_suffix (pre ▸ legal)
  refine substitute_bind (a := selection) (P := ScopeSelectionOK s)
    (Q := fun p : ScopeResult => ScopeReplayOK s p.2) ?_ ?_
))

set_option hygiene false in
local macro "scope_intern" : tactic => `(tactic| (
  obtain ⟨s₂, shape⟩ := selected
  dsimp only [ScopeSelectionOK] at wf
  simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  obtain ⟨⟨result, store'⟩, mid, internRun, run⟩ := bind_body_ok run
  have source := scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern_src wf.1 legal internRun
  rw [source, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  replace wf := scope_intern_wf wf source
))

-- The recursive calls may extend the arenas before the parent interns its shifted node.
private theorem verified_scope_engine.shift_src_with_wf
    {s : scope_backend.Storage} {e cutoff amount : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.shift.Storage s e cutoff amount).eval
      (Twin.Body.Kernel.verified_scope_engine.shift.Storage s e cutoff amount).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.shift SI s e cutoff amount = Result.ok r ∧ ScopeReplayOK s r.2 := by
  have wf0 : ScopeReplayOK s s := ⟨wf, TermArenasExtend.refl _⟩
  rw [Twin.Body.Kernel.verified_scope_engine.shift.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK s p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.shift SI p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok r ∧ ScopeReplayOK s r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, cutoff, amount) q r rest run).2 wf0 legal
  intro _ ⟨s₁, e, cutoff, amount⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.shift.eq_def]
  by_cases zero : amount = 0#u32
  · rw [ite_eq_left zero]
    replace run := (evalWith_dite_pos zero).symm.trans run
    scope_return run
  · rw [ite_eq_right zero]
    replace run := (evalWith_dite_neg zero).symm.trans run
    scope_read_bound
    by_cases small : bound ≤ threshold
    · rw [ite_eq_left small]
      replace run := (evalWith_dite_pos small).symm.trans run
      scope_return run
    · rw [ite_eq_right small]
      replace run := (evalWith_dite_neg small).symm.trans run
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          have source := (MBody.evalWith_lift_ok step).1
          refine ⟨source, ?_⟩
          obtain ⟨shifted, _, source⟩ := bind_eq_ok source
          cases shifted <;> (cases Result.ok_injective source; exact wf)
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result <;> scope_return run

private theorem scope_save_subst_wf {s₀ s s' : scope_backend.Storage} {e value depth r : U32}
    (wf : ScopeReplayOK s₀ s) (source : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e value depth r = Result.ok s') :
    ScopeReplayOK s₀ s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at source
  unwind source
  all_goals
    cases Result.ok_injective source
    have terms := wf.1
    cases terms
    exact ⟨by constructor <;> assumption,
      ⟨wf.2.packed, wf.2.extra, wf.2.level_args, wf.2.wide_masks, wf.2.nats, wf.2.strs, wf.2.byte_arrays⟩⟩

private theorem scope_save_block_wf {s₀ s s' : scope_backend.Storage} {e depth r : U32}
    (wf : ScopeReplayOK s₀ s) (source : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e depth r = Result.ok s') :
    ScopeReplayOK s₀ s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at source
  obtain ⟨_, _, source⟩ := bind_eq_ok source
  cases Result.ok_injective source
  have terms := wf.1
  cases terms
  exact ⟨by constructor <;> assumption,
    ⟨wf.2.packed, wf.2.extra, wf.2.level_args, wf.2.wide_masks, wf.2.nats, wf.2.strs, wf.2.byte_arrays⟩⟩

set_option hygiene false in
local macro "scope_shift_argument" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, shiftRun, step⟩ := bind_body_ok step
  obtain ⟨source, shiftedWF⟩ := verified_scope_engine.shift_src_with_wf wf.1 stepLegal shiftRun
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace wf : ScopeReplayOK s _ := ⟨shiftedWF.1, wf.2.trans shiftedWF.2⟩
  scope_return step
))
-- The traversal carries the returned storage through recursive calls and the cache write.
private theorem verified_scope_engine.subst_src_with_wf
    {s : scope_backend.Storage} {e argument depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.subst.Storage s e argument depth).eval
      (Twin.Body.Kernel.verified_scope_engine.subst.Storage s e argument depth).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.subst SI s e argument depth = Result.ok r ∧ ScopeReplayOK s r.2 := by
  have wf0 : ScopeReplayOK s s := ⟨wf, TermArenasExtend.refl _⟩
  rw [Twin.Body.Kernel.verified_scope_engine.subst.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK s p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.subst SI p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok r ∧ ScopeReplayOK s r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, argument, depth) q r rest run).2 wf0 legal
  intro _ ⟨s₁, e, argument, depth⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.subst.eq_def]
  scope_read_bound
  by_cases small : bound ≤ threshold
  · rw [ite_eq_left small]
    replace run := (evalWith_dite_pos small).symm.trans run
    scope_return run
  · rw [ite_eq_right small]
    replace run := (evalWith_dite_neg small).symm.trans run
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    have lookupSource : scope_store.Store.cached_subst SI s₁ e argument depth = Result.ok cached := lookup
    rw [lookupSource, bind_ok]
    cases cached with
    | some index => scope_return run
    | none =>
      dsimp only at run ⊢
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          obtain ⟨⟨replaceIndex, index⟩, find, step⟩ := bind_lift_ok step
          rw [find, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          by_cases replaceIt : replaceIndex = true
          · rw [ite_eq_left replaceIt]
            replace step := (evalWith_dite_pos replaceIt).symm.trans step
            scope_shift_argument
          · rw [ite_eq_right replaceIt]
            replace step := (evalWith_dite_neg replaceIt).symm.trans step
            scope_return step
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result with
          | none => scope_return run
          | some index =>
            dsimp only at run ⊢
            obtain ⟨store3, saved, run⟩ := bind_lift_ok run
            have ret := (MBody.evalWith_lift_ok run).1
            cases Result.ok_injective ret
            rw [saved, bind_ok]
            exact ⟨rfl, scope_save_subst_wf (value := argument) wf saved⟩

-- The traversal carries the returned storage through recursive calls and the cache write.
private theorem verified_scope_engine.block_src_with_wf
    {s : scope_backend.Storage} {e depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.block.Storage s e depth).eval
      (Twin.Body.Kernel.verified_scope_engine.block.Storage s e depth).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.block SI s e depth = Result.ok r ∧ ScopeReplayOK s r.2 := by
  have wf0 : ScopeReplayOK s s := ⟨wf, TermArenasExtend.refl _⟩
  rw [Twin.Body.Kernel.verified_scope_engine.block.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK s p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.block SI p.1 p.2.1 p.2.2 = Result.ok r ∧ ScopeReplayOK s r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, depth) q r rest run).2 wf0 legal
  intro _ ⟨s₁, e, depth⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.block.eq_def]
  scope_read_bound
  by_cases small : bound ≤ threshold
  · rw [ite_eq_left small]
    replace run := (evalWith_dite_pos small).symm.trans run
    scope_return run
  · rw [ite_eq_right small]
    replace run := (evalWith_dite_neg small).symm.trans run
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    have lookupSource : scope_store.Store.cached_block SI s₁ e depth = Result.ok cached := lookup
    rw [lookupSource, bind_ok]
    cases cached with
    | some index => scope_return run
    | none =>
      dsimp only at run ⊢
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          obtain ⟨countValue, count, step⟩ := bind_lift_ok step
          rw [count, bind_ok]
          obtain ⟨limit, cast, step⟩ := bind_lift_ok step
          rw [cast, bind_ok]
          by_cases oversized : countValue > limit
          · rw [ite_eq_left oversized]
            replace step := (evalWith_dite_pos oversized).symm.trans step
            scope_return step
          · rw [ite_eq_right oversized]
            replace step := (evalWith_dite_neg oversized).symm.trans step
            obtain ⟨_, cast, step⟩ := bind_lift_ok step
            rw [cast, bind_ok]
            obtain ⟨⟨replaceIndex, index⟩, find, step⟩ := bind_lift_ok step
            rw [find, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            by_cases replaceIt : replaceIndex = true
            · rw [ite_eq_left replaceIt]
              replace step := (evalWith_dite_pos replaceIt).symm.trans step
              obtain ⟨_, cast, step⟩ := bind_lift_ok step
              rw [cast, bind_ok]
              obtain ⟨_, argument, step⟩ := bind_lift_ok step
              rw [argument, bind_ok]
              scope_shift_argument
            · rw [ite_eq_right replaceIt]
              replace step := (evalWith_dite_neg replaceIt).symm.trans step
              scope_return step
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result with
          | none => scope_return run
          | some index =>
            dsimp only at run ⊢
            obtain ⟨store3, saved, run⟩ := bind_lift_ok run
            have ret := (MBody.evalWith_lift_ok run).1
            cases Result.ok_injective ret
            rw [saved, bind_ok]
            exact ⟨rfl, scope_save_block_wf wf saved⟩

private theorem scope_set_arguments_wf {s s' : scope_backend.Storage} {values : alloc.vec.Vec U32}
    (wf : TermStoreWF s) (source : s.set_arguments values = Result.ok s') :
    ScopeReplayOK s s' := by
  unfold scope_backend.Storage.set_arguments at source
  unwind source
  all_goals
    cases Result.ok_injective source
    cases wf
    exact ⟨by constructor <;> assumption,
      ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _,
       ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _⟩⟩

private theorem scope_backend.Storage.single_src
    {s : scope_backend.Storage} {e value depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.single s e value depth).eval
      (Twin.Body.Kernel.scope_backend.Storage.single s e value depth).entry q =
        Result.ok (r, rest)) :
    s.single e value depth = Result.ok r ∧ ScopeReplayOK s r.2 := by
  rw [Twin.Body.Kernel.scope_backend.Storage.single.eq_body] at run
  exact verified_scope_engine.subst_src_with_wf wf legal run

private theorem scope_backend.Storage.many_src
    {s : scope_backend.Storage} {e : U32} {values : alloc.vec.Vec U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.many s e values).eval
      (Twin.Body.Kernel.scope_backend.Storage.many s e values).entry q = Result.ok (r, rest)) :
    s.many e values = Result.ok r ∧ ScopeReplayOK s r.2 := by
  rw [Twin.Body.Kernel.scope_backend.Storage.many.eq_body] at run
  unfold scope_backend.Storage.many
  obtain ⟨empty, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  by_cases noValues : empty = true
  · rw [ite_eq_left noValues]
    have fin := (body_lift_ok ((body_dite_pos noValues).symm.trans run)).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact ⟨wf, TermArenasExtend.refl _⟩
  · rw [ite_eq_right noValues]
    replace run := (body_dite_neg noValues).symm.trans run
    obtain ⟨bound, mid, read, run⟩ := body_bind_ok run
    have boundSource := scope_backend.Storage.short_bound_at_src wf.packed legal read
    rw [boundSource, bind_ok]
    by_cases closed : bound = 0#u16
    · rw [ite_eq_left closed]
      have fin := (body_lift_ok ((body_dite_pos closed).symm.trans run)).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin
      exact ⟨wf, TermArenasExtend.refl _⟩
    · rw [ite_eq_right closed]
      replace run := (body_dite_neg closed).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨bound', mid, read, run⟩ := body_bind_ok run
      have same := Result.ok_injective
        (boundSource.symm.trans (scope_backend.Storage.short_bound_at_src wf.packed legal read))
      subst bound'
      simp only [bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      by_cases one : bound = 1#u16
      · rw [ite_eq_left one]
        replace run := (body_dite_pos one).symm.trans run
        obtain ⟨_, offset, run⟩ := body_bind_lift_ok run
        rw [offset, bind_ok]
        obtain ⟨_, index, run⟩ := body_bind_lift_ok run
        rw [index, bind_ok]
        exact scope_backend.Storage.single_src wf legal run
      · rw [ite_eq_right one]
        replace run := (body_dite_neg one).symm.trans run
        obtain ⟨_, args, run⟩ := body_bind_lift_ok run
        rw [args, bind_ok]
        have setWF := scope_set_arguments_wf wf args
        obtain ⟨src, post⟩ := verified_scope_engine.block_src_with_wf setWF.1 legal run
        exact ⟨src, post.1, setWF.2.trans post.2⟩

private theorem term.scope_adapter.single_src
    {t : term.Terms} {e value depth : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.scope_adapter.single t e value depth).eval
      (Twin.Body.Kernel.term.scope_adapter.single t e value depth).entry q = Result.ok (r, rest)) :
    term.scope_adapter.single t e value depth = Result.ok r ∧
      TermStoreWF r.2.scope ∧ TermArenasExtend t.scope r.2.scope ∧ r.2.u = t.u := by
  rw [Twin.Body.Kernel.term.scope_adapter.single.eq_body] at run
  unfold term.scope_adapter.single
  obtain ⟨⟨_, _⟩, _, single, finish⟩ := body_bind_ok run
  obtain ⟨src, wf'⟩ := scope_backend.Storage.single_src wf legal single
  rw [src, bind_ok]
  have fin := (body_lift_ok finish).1
  refine ⟨fin, ?_⟩
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  cases Result.ok_injective fin
  exact ⟨wf'.1, wf'.2, rfl⟩

/-- A returning multi-variable substitution through the scope adapter agrees with the source call
and preserves term-store well-formedness, arena extension, and universes. -/
theorem term.scope_adapter.many_src
    {t : term.Terms} {e : U32} {values : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.scope_adapter.many t e values).eval
      (Twin.Body.Kernel.term.scope_adapter.many t e values).entry q = Result.ok (r, rest)) :
    term.scope_adapter.many t e values = Result.ok r ∧
      TermStoreWF r.2.scope ∧ TermArenasExtend t.scope r.2.scope ∧ r.2.u = t.u := by
  rw [Twin.Body.Kernel.term.scope_adapter.many.eq_body] at run
  unfold term.scope_adapter.many
  by_cases one : values.len = 1#usize
  · rw [ite_eq_left one]
    replace run := (body_dite_pos one).symm.trans run
    obtain ⟨_, value, run⟩ := body_bind_lift_ok run
    rw [value, bind_ok]
    exact term.scope_adapter.single_src terms legal run
  · rw [ite_eq_right one]
    replace run := (body_dite_neg one).symm.trans run
    obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
    rw [copied, bind_ok]
    obtain ⟨⟨_, _⟩, _, many, finish⟩ := body_bind_ok run
    obtain ⟨src, wf'⟩ := scope_backend.Storage.many_src terms legal many
    rw [src, bind_ok]
    have fin := (body_lift_ok finish).1
    refine ⟨fin, ?_⟩
    obtain ⟨_, _, fin⟩ := bind_eq_ok fin
    cases Result.ok_injective fin
    exact ⟨wf'.1, wf'.2, rfl⟩

/-- A returning substitution through a mapped term store returns the source term and store and
preserves term-store well-formedness, arena extension, and universes. -/
theorem term.Terms.subst_many_src
    {t : term.Terms} {e : U32} {values : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_many t e values).eval
      (Twin.Body.Kernel.term.Terms.subst_many t e values).entry q = Result.ok (r, rest)) :
    t.subst_many e values = Result.ok r ∧
      TermStoreWF r.2.scope ∧ TermArenasExtend t.scope r.2.scope ∧ r.2.u = t.u := by
  rw [Twin.Body.Kernel.term.Terms.subst_many.eq_body] at run
  exact term.scope_adapter.many_src terms legal run

/-- A returning single substitution at depth through a mapped term store agrees with the source
call and preserves term-store well-formedness, arena extension, and universes. -/
theorem term.Terms.subst_at_src
    {t : term.Terms} {e val depth : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_at t e val depth).eval
      (Twin.Body.Kernel.term.Terms.subst_at t e val depth).entry q = Result.ok (r, rest)) :
    t.subst_at e val depth = Result.ok r ∧
      TermStoreWF r.2.scope ∧ TermArenasExtend t.scope r.2.scope ∧ r.2.u = t.u := by
  rw [Twin.Body.Kernel.term.Terms.subst_at.eq_body] at run
  exact term.scope_adapter.single_src terms legal run

/-- A returning single substitution at depth zero through a mapped term store agrees with the
source call and preserves term-store well-formedness, arena extension, and universes. -/
theorem term.Terms.subst_src
    {t : term.Terms} {e val : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst t e val).eval
      (Twin.Body.Kernel.term.Terms.subst t e val).entry q = Result.ok (r, rest)) :
    t.subst e val = Result.ok r ∧
      TermStoreWF r.2.scope ∧ TermArenasExtend t.scope r.2.scope ∧ r.2.u = t.u := by
  rw [Twin.Body.Kernel.term.Terms.subst.eq_body] at run
  exact term.Terms.subst_at_src terms legal run

end ScopeSubstitution

end Leap.Host.Transfer
