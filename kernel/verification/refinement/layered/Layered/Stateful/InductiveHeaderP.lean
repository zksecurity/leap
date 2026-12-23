import Layered.Stateful.DeclareNodeP
import Layered.Stateful.WorkerSubstituteP
import LeapRefinement.Transfer.Twin.InductiveHeader
import LeapRefinement.Host.Twin.Bodies.L012_0
import LeapRefinement.Host.Twin.Bodies.L016_0
import LeapRefinement.Host.Twin.Bodies.L017_0

/-! Source replay for `inductive::copy_levels` and `inductive::Nested::instantiate_params`. -/

set_option autoImplicit false

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms

private theorem bind_ok_of {α β : Type} {f : Result α} {g : α → Result β} {a : α} {b : β}
    (hf : f = .ok a) (hg : g a = .ok b) : Aeneas.Std.bind f g = .ok b := by
  rw [hf, bind_ok]; exact hg

private abbrev LevelHintsOK (t : term.Terms) : Prop :=
  ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev CopyStoreOK (t : term.Terms) : Prop :=
  TermStoreWF t.scope ∧ ArenaWF t.u.levels ∧ LevelHintsOK t

private abbrev CopyGoMap :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem terms_level_copy_wf {t t' : term.Terms} {u : level_ast.Univ} {i : U32}
    (ht : CopyStoreOK t) (h : term.Terms.level t u = .ok (i, t')) :
    CopyStoreOK t' := by
  unfold term.Terms.level at h
  obtain ⟨⟨_, u'⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hlv', hlm'⟩ := term.Universes.level_wf ht.2.1 ht.2.2 hu
  exact ⟨ht.1, hlv', hlm'⟩

private theorem levelCopy_mk_max_copy_wf {self self' : inductive.LevelCopy} {t t' : term.Terms}
    {l1 l2 i : U32} (ht : CopyStoreOK t)
    (h : inductive.LevelCopy.mk_max self t l1 l2 = .ok (i, self', t')) :
    CopyStoreOK t' := by
  unfold inductive.LevelCopy.mk_max at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ht)
    | (cases Result.ok_injective h; exact terms_level_copy_wf ht (by assumption))

private theorem levelCopy_mk_imax_copy_wf {self self' : inductive.LevelCopy} {t t' : term.Terms}
    {l1 l2 i : U32} (ht : CopyStoreOK t)
    (h : inductive.LevelCopy.mk_imax self t l1 l2 = .ok (i, self', t')) :
    CopyStoreOK t' := by
  unfold inductive.LevelCopy.mk_imax at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ht)
    | (cases Result.ok_injective h; exact terms_level_copy_wf ht (by assumption))
    | exact levelCopy_mk_max_copy_wf ht h

/-- `inductive::LevelCopy::level` preserves term-store well-formedness, level-arena well-formedness,
and flat level-map hints. -/
theorem levelCopy_level_copy_wf :
    ∀ (self : inductive.LevelCopy) (t : term.Terms) (l : U32)
      (out : (U32 × Bool) × inductive.LevelCopy × term.Terms),
      inductive.LevelCopy.level self t l = .ok out →
      (TermStoreWF t.scope ∧ ArenaWF t.u.levels ∧
        ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      TermStoreWF out.2.2.scope ∧ ArenaWF out.2.2.u.levels ∧
        ∀ fm, (alloc.sync.Arc.deref out.2.2.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
  partial_induct inductive.LevelCopy.level
  intro loop ih self t l out h ht
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some _ => cases Result.ok_injective h; exact ht
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, _, h⟩ := bind_eq_ok h
    cases u with
    | Zero =>
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact ht
    | Param _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨o1, _⟩, _, h⟩ := bind_eq_ok h
      cases o1 with
      | none =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht
    | Succ a =>
      obtain ⟨⟨⟨a1, rep⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      have ht1 := ih self t a _ h1 ht
      cases rep with
      | true =>
        obtain ⟨⟨_, t2⟩, hlev, h⟩ := bind_eq_ok h
        have ht2 := terms_level_copy_wf ht1 hlev
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht2
      | false =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht1
    | Max a b =>
      obtain ⟨⟨⟨a1, repA⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      have ht1 := ih self t a _ h1 ht
      obtain ⟨⟨⟨b1, repB⟩, self2, t2⟩, h2, h⟩ := bind_eq_ok h
      have ht2 := ih self1 t1 b _ h2 ht1
      cases repA <;> cases repB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht2
      · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
        have ht3 := levelCopy_mk_max_copy_wf ht2 hmk
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht3
      · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
        have ht3 := levelCopy_mk_max_copy_wf ht2 hmk
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht3
      · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
        have ht3 := levelCopy_mk_max_copy_wf ht2 hmk
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht3
    | IMax a b =>
      obtain ⟨⟨⟨a1, repA⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      have ht1 := ih self t a _ h1 ht
      obtain ⟨⟨⟨b1, repB⟩, self2, t2⟩, h2, h⟩ := bind_eq_ok h
      have ht2 := ih self1 t1 b _ h2 ht1
      cases repA <;> cases repB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht2
      · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
        have ht3 := levelCopy_mk_imax_copy_wf ht2 hmk
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht3
      · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
        have ht3 := levelCopy_mk_imax_copy_wf ht2 hmk
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht3
      · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
        have ht3 := levelCopy_mk_imax_copy_wf ht2 hmk
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ht3

/-- `inductive::copy_levels::go_loop` preserves term-store well-formedness, level-arena well-formedness,
and flat level-map hints. -/
theorem copy_levels_go_loop_copy_wf (e c c1 : U32) (empty empty1 : Bool)
    (us : smallvec.SmallVec (Array U32 4#usize) U32)
    (cache : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (copy : inductive.LevelCopy)
      (acc : alloc.vec.Vec U32) (out : term.Terms × inductive.LevelCopy × alloc.vec.Vec U32),
      inductive.copy_levels.go_loop iter t e copy cache c empty c1 empty1 us acc = .ok out →
      (TermStoreWF t.scope ∧ ArenaWF t.u.levels ∧
        ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      TermStoreWF out.1.scope ∧ ArenaWF out.1.u.levels ∧
        ∀ fm, (alloc.sync.Arc.deref out.1.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
  partial_induct inductive.copy_levels.go_loop
  intro loop ih iter t copy acc out h ht
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact ht
  | some l =>
    obtain ⟨⟨_, copy1, t1⟩, hl, h⟩ := bind_eq_ok h
    have ht1 := levelCopy_level_copy_wf _ _ _ _ hl ht
    obtain ⟨acc1, _, h⟩ := bind_eq_ok h
    exact ih iter1 t1 copy1 acc1 out h ht1

private theorem copy_levels_go_tail {own : Option InputId} {t2 t' : term.Terms} {e0 r : U32}
    {copy1 copy' : inductive.LevelCopy} {cache1 cache' : CopyGoMap}
    {n : expr_ast.Node} {q rest : Cursor pureSignature}
    {calls : Unit → (term.Terms × U32 × inductive.LevelCopy × CopyGoMap) →
      Core pureSignature (U32 × term.Terms × inductive.LevelCopy × CopyGoMap)}
    (ht2 : CopyStoreOK t2)
    (legS1 : AllReplies (LegalReply pureClosures own) q)
    (lrun : ((MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref t2)).bind fun s2 =>
      (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.same_node s2 e0 n)).bind fun b =>
      if b = true then
        MBody.lift (do
          let (_, cache2) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache1 e0 e0
          Result.ok (e0, t2, copy1, cache2))
      else
        (MBody.ofBody (Twin.Body.Kernel.term.Terms.node t2 n)).bind fun a =>
          MBody.lift (let (r1, t3) := a; do
            let (_, cache2) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
              rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache1 e0 r1
            Result.ok (r1, t3, copy1, cache2))).evalWith calls
      ((MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref t2)).bind fun s2 =>
        (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.same_node s2 e0 n)).bind fun b =>
        if b = true then
          MBody.lift (do
            let (_, cache2) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
              rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache1 e0 e0
            Result.ok (e0, t2, copy1, cache2))
        else
          (MBody.ofBody (Twin.Body.Kernel.term.Terms.node t2 n)).bind fun a =>
            MBody.lift (let (r1, t3) := a; do
              let (_, cache2) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache1 e0 r1
              Result.ok (r1, t3, copy1, cache2))).entry q = .ok ((r, t', copy', cache'), rest)) :
    (do
      let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t2
      let b ← scope_backend.Storage.same_node s2 e0 n
      if b then do
        let (_, cache2) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache1 e0 e0
        Result.ok (e0, t2, copy1, cache2)
      else do
        let (r1, t3) ← term.Terms.node t2 n
        let (_, cache2) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache1 e0 r1
        Result.ok (r1, t3, copy1, cache2)) = .ok (r, t', copy', cache') ∧
      CopyStoreOK t' := by
  obtain ⟨s2, hs2, lrun⟩ := bind_lift_ok lrun
  have hs2' : s2 = t2.scope := by
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
    exact (Result.ok_injective hs2).symm
  subst hs2'
  obtain ⟨b, _, snRun, lrun⟩ := bind_body_ok lrun
  have hsn := scope_backend.Storage.same_node_src ht2.1.packed.base ht2.1.extra.base
    ht2.1.level_args.base ht2.1.nats.base ht2.1.strs.base ht2.1.byte_arrays.base legS1 snRun
  obtain ⟨_, preSn⟩ := body_prefix _ _ snRun
  have legSn := allReplies_suffix (preSn ▸ legS1)
  cases b with
  | true =>
    replace lrun := (evalWith_dite_pos (rfl : true = true)).symm.trans lrun
    have hfin := (MBody.evalWith_lift_ok lrun).1
    obtain ⟨⟨_, cache2⟩, hc2, hfin⟩ := bind_eq_ok hfin
    cases Result.ok_injective hfin
    exact ⟨bind_ok_of hs2 (bind_ok_of hsn (bind_ok_of hc2 rfl)), ht2⟩
  | false =>
    replace lrun := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans lrun
    obtain ⟨⟨r1, t3⟩, _, nRun, lrun⟩ := bind_body_ok lrun
    have hn := term.Terms.node_src ht2.1 ht2.2.1 legSn nRun
    obtain ⟨hu3, hspec3⟩ := Layered.Terms.terms_node_spec ht2.1 hn
    have hfin := (MBody.evalWith_lift_ok lrun).1
    obtain ⟨⟨_, cache2⟩, hc2, hfin⟩ := bind_eq_ok hfin
    cases Result.ok_injective hfin
    exact ⟨bind_ok_of hs2 (bind_ok_of hsn (bind_ok_of hn (bind_ok_of hc2 rfl))),
      ⟨hspec3.1, by rw [hu3]; exact ht2.2.1, fun fm hfm => ht2.2.2 fm (by rw [← hu3]; exact hfm)⟩⟩

private noncomputable abbrev copyLevelsBinopMBody (t0 : term.Terms) (a b : U32)
    (copy0 : inductive.LevelCopy) (cache0 : CopyGoMap) (mk : U32 → U32 → expr_ast.Node) :
    MBody pureSignature Unit
      (fun _ => term.Terms × U32 × inductive.LevelCopy × CopyGoMap)
      (fun _ => U32 × term.Terms × inductive.LevelCopy × CopyGoMap)
      (Sum (term.Terms × inductive.LevelCopy × CopyGoMap × expr_ast.Node)
        (U32 × term.Terms × inductive.LevelCopy × CopyGoMap)) :=
  (MBody.call () (t0, a, copy0, cache0)).bind fun r1 =>
  (MBody.call () (r1.2.1, b, r1.2.2.1, r1.2.2.2)).bind fun r2 =>
    MBody.lift (Result.ok (Sum.inl (r2.2.1, r2.2.2.1, r2.2.2.2, mk r1.1 r2.1)))

private theorem copy_levels_go_binop {own : Option InputId}
    {calls : (u : Unit) →
      (term.Terms × U32 × inductive.LevelCopy × CopyGoMap) →
      Core pureSignature (U32 × term.Terms × inductive.LevelCopy × CopyGoMap)}
    {t0 : term.Terms} {a b : U32} {copy0 : inductive.LevelCopy} {cache0 : CopyGoMap}
    {mk : U32 → U32 → expr_ast.Node} {midVn midS1 : Cursor pureSignature}
    {s1 : Sum (term.Terms × inductive.LevelCopy × CopyGoMap × expr_ast.Node)
      (U32 × term.Terms × inductive.LevelCopy × CopyGoMap)}
    (ih : ∀ (u : Unit) (arg : term.Terms × U32 × inductive.LevelCopy × CopyGoMap)
      (q : Cursor pureSignature) (out : U32 × term.Terms × inductive.LevelCopy × CopyGoMap)
      (tail : Cursor pureSignature),
      calls u arg q = .ok (out, tail) →
      (∃ u, q = u ++ tail) ∧
      (CopyStoreOK arg.1 → AllReplies (LegalReply pureClosures own) q →
        inductive.copy_levels.go arg.1 arg.2.1 arg.2.2.1 arg.2.2.2 = .ok out ∧
          CopyStoreOK out.2.1))
    (ht0 : CopyStoreOK t0) (leg1 : AllReplies (LegalReply pureClosures own) midVn)
    (br : (copyLevelsBinopMBody t0 a b copy0 cache0 mk).evalWith calls
      (copyLevelsBinopMBody t0 a b copy0 cache0 mk).entry midVn = .ok (s1, midS1)) :
    (do
      let (i, t1, copy1, cache1) ← inductive.copy_levels.go t0 a copy0 cache0
      let (i1, t2, copy2, cache2) ← inductive.copy_levels.go t1 b copy1 cache1
      Result.ok (Sum.inl (t2, copy2, cache2, mk i i1))) = .ok s1 ∧
    Sum.elim (fun p => CopyStoreOK p.1) (fun p => CopyStoreOK p.2.1) s1 ∧
    AllReplies (LegalReply pureClosures own) midS1 := by
  obtain ⟨⟨i, t1, copy1, cache1⟩, mid1, c1, br⟩ := MBody.evalWith_bind_ok br
  obtain ⟨⟨_, pre1⟩, h1⟩ := ih () (t0, a, copy0, cache0) _ _ mid1 (MBody.evalWith_call_ok c1)
  obtain ⟨hsrc1, ht1⟩ := h1 ht0 leg1
  have leg2 := allReplies_suffix (pre1 ▸ leg1)
  obtain ⟨⟨i1, t2, copy2, cache2⟩, mid2, c2, br⟩ := MBody.evalWith_bind_ok br
  obtain ⟨⟨_, pre2⟩, h2⟩ := ih () (t1, b, copy1, cache1) _ _ mid2 (MBody.evalWith_call_ok c2)
  obtain ⟨hsrc2, ht2⟩ := h2 ht1 leg2
  obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok br
  cases Result.ok_injective hfin
  exact ⟨bind_ok_of hsrc1 (bind_ok_of hsrc2 rfl), ht2, allReplies_suffix (pre2 ▸ leg2)⟩

private noncomputable abbrev copyLevelsConstMBody (t0 : term.Terms) (e0 : U32)
    (copy0 : inductive.LevelCopy) (cache0 : CopyGoMap) (c : U32) (empty : Bool) :
    MBody pureSignature Unit
      (fun _ => term.Terms × U32 × inductive.LevelCopy × CopyGoMap)
      (fun _ => U32 × term.Terms × inductive.LevelCopy × CopyGoMap)
      (Sum (term.Terms × inductive.LevelCopy × CopyGoMap × expr_ast.Node)
        (U32 × term.Terms × inductive.LevelCopy × CopyGoMap)) :=
  (if empty = true then
      MBody.lift (do
        let ua1 ← expr_ast.universe_args.UniverseArgs.new (alloc.vec.Vec.new U32)
        Result.ok (t0, copy0, ua1))
    else
      (MBody.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref t0)).bind fun s2 =>
      (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.const_universe_args s2 e0)).bind fun us =>
      (MBody.lift (smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U32) us)).bind fun i =>
      (MBody.lift (SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
        (ArrayT4.Insts.SmallvecArray U32) us)).bind fun iter =>
      (MBody.ofBody (Twin.Body.Kernel.inductive.copy_levels.go_loop iter t0 e0 copy0 cache0 c empty c empty us
        (alloc.vec.Vec.with_capacity U32 i))).bind fun a =>
      MBody.lift (do
        let ua1 ← expr_ast.universe_args.UniverseArgs.new a.2.2
        Result.ok (a.1, a.2.1, ua1))).bind fun a =>
    MBody.lift (Result.ok (Sum.inl (a.1, a.2.1, cache0, expr_ast.Node.Const c a.2.2)))

private theorem copy_levels_go_const {own : Option InputId}
    {calls : (u : Unit) →
      (term.Terms × U32 × inductive.LevelCopy × CopyGoMap) →
      Core pureSignature (U32 × term.Terms × inductive.LevelCopy × CopyGoMap)}
    {t0 : term.Terms} {e0 : U32} {copy0 : inductive.LevelCopy} {cache0 : CopyGoMap}
    {c : U32} {empty : Bool} {midVn midS1 : Cursor pureSignature}
    {s1 : Sum (term.Terms × inductive.LevelCopy × CopyGoMap × expr_ast.Node)
      (U32 × term.Terms × inductive.LevelCopy × CopyGoMap)}
    (ht0 : CopyStoreOK t0) (leg1 : AllReplies (LegalReply pureClosures own) midVn)
    (s1Run : (copyLevelsConstMBody t0 e0 copy0 cache0 c empty).evalWith calls
      (copyLevelsConstMBody t0 e0 copy0 cache0 c empty).entry midVn = .ok (s1, midS1)) :
    ((if empty then do
        let ua1 ← expr_ast.universe_args.UniverseArgs.new (alloc.vec.Vec.new U32)
        Result.ok (t0, copy0, ua1)
      else do
        let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t0
        let us ← scope_backend.Storage.const_universe_args s2 e0
        let i ← smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U32) us
        let out := alloc.vec.Vec.with_capacity U32 i
        let iter ← SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
          (ArrayT4.Insts.SmallvecArray U32) us
        let (t2, lc1, out1) ← inductive.copy_levels.go_loop iter t0 e0 copy0 cache0 c empty c empty us out
        let ua1 ← expr_ast.universe_args.UniverseArgs.new out1
        Result.ok (t2, lc1, ua1)) >>= fun x =>
      let (t1, lc, ua) := x
      Result.ok (Sum.inl (t1, lc, cache0, expr_ast.Node.Const c ua))) = .ok s1 ∧
    Sum.elim (fun p => CopyStoreOK p.1) (fun p => CopyStoreOK p.2.1) s1 ∧
    AllReplies (LegalReply pureClosures own) midS1 := by
  obtain ⟨⟨t1, lc, ua⟩, midC, cRun, s1Run⟩ := MBody.evalWith_bind_ok s1Run
  obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
  cases Result.ok_injective hfin
  cases empty with
  | true =>
    replace cRun := (evalWith_dite_pos (rfl : true = true)).symm.trans cRun
    obtain ⟨hcFin, rfl⟩ := MBody.evalWith_lift_ok cRun
    obtain ⟨ua1, hua1, hcFin⟩ := bind_eq_ok hcFin
    cases Result.ok_injective hcFin
    exact ⟨bind_ok_of (bind_ok_of hua1 rfl) rfl, ht0, leg1⟩
  | false =>
    replace cRun := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans cRun
    obtain ⟨s2, hs2, cRun⟩ := bind_lift_ok cRun
    have hs2' : s2 = t0.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
      exact (Result.ok_injective hs2).symm
    subst hs2'
    obtain ⟨us, _, usRun, cRun⟩ := bind_body_ok cRun
    have hus := scope_backend.Storage.const_universe_args_src ht0.1.packed ht0.1.level_args leg1 usRun
    obtain ⟨_, preUs⟩ := body_prefix _ _ usRun
    have leg2 := allReplies_suffix (preUs ▸ leg1)
    obtain ⟨i, hi, cRun⟩ := bind_lift_ok cRun
    obtain ⟨iter, hiter, cRun⟩ := bind_lift_ok cRun
    obtain ⟨⟨t2, lc1, out1⟩, _, lpRun, cRun⟩ := bind_body_ok cRun
    have hlp := inductive.copy_levels.go_loop_src ht0.2.1 ht0.2.2 leg2 lpRun
    have ht2 := copy_levels_go_loop_copy_wf _ _ _ _ _ _ _ _ _ _ _ _ hlp ht0
    obtain ⟨_, preLp⟩ := body_prefix _ _ lpRun
    obtain ⟨hcFin, rfl⟩ := MBody.evalWith_lift_ok cRun
    obtain ⟨ua1, hua1, hcFin⟩ := bind_eq_ok hcFin
    cases Result.ok_injective hcFin
    exact ⟨bind_ok_of (bind_ok_of hs2 (bind_ok_of hus (bind_ok_of hi (bind_ok_of hiter
      (bind_ok_of hlp (bind_ok_of hua1 rfl)))))) rfl, ht2, allReplies_suffix (preLp ▸ leg2)⟩

/-- A legal twin run of `inductive::copy_levels::go` agrees with the source equation,
threading term-store and universe-interner invariants across recursive calls. -/
theorem inductive.copy_levels.go_src {own : Option InputId} {t t' : term.Terms} {e r : U32}
    {copy copy' : inductive.LevelCopy} {cache cache' : CopyGoMap}
    {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.copy_levels.go t e copy cache).eval
      (Twin.Body.Kernel.inductive.copy_levels.go t e copy cache).entry q =
        .ok ((r, t', copy', cache'), rest)) :
    inductive.copy_levels.go t e copy cache = .ok (r, t', copy', cache') := by
  rw [Twin.Body.Kernel.inductive.copy_levels.go.eq_body] at run
  let spec (_ : Unit) (p : term.Terms × U32 × inductive.LevelCopy × CopyGoMap)
      (cursor : Cursor pureSignature) (out : U32 × term.Terms × inductive.LevelCopy × CopyGoMap)
      (tail : Cursor pureSignature) :=
    (∃ u, cursor = u ++ tail) ∧
      (CopyStoreOK p.1 → AllReplies (LegalReply pureClosures own) cursor →
        inductive.copy_levels.go p.1 p.2.1 p.2.2.1 p.2.2.2 = .ok out ∧ CopyStoreOK out.2.1)
  refine ((Body.mutual_spec (spec := spec) _ ?_ () (t, e, copy, cache) q (r, t', copy', cache') rest run).2
    ⟨terms, levels, levelMap⟩ legal).1
  intro _ ⟨t0, e0, copy0, cache0⟩ calls ih cursor out tail lrun
  have hpre : ∀ k x q w r, calls k x q = .ok (w, r) → ∃ u, q = u ++ r := fun k x q w r hr => (ih k x q w r hr).1
  refine ⟨member_prefix hpre _ _ lrun, fun ht0 leg0 => ?_⟩
  dsimp only at ht0 lrun ⊢
  rw [inductive.copy_levels.go.eq_def]
  obtain ⟨o, ho, lrun⟩ := bind_lift_ok lrun
  rw [ho, bind_ok]
  cases o with
  | some rv =>
    cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
    exact ⟨rfl, ht0⟩
  | none =>
    obtain ⟨s0, hs0, lrun⟩ := bind_lift_ok lrun
    have hs0' : s0 = t0.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs0
      exact (Result.ok_injective hs0).symm
    subst hs0'
    obtain ⟨nv, midVn, vnRun, lrun⟩ := bind_body_ok lrun
    have hvn := scope_backend.Storage.view_node_src ht0.1.packed ht0.1.extra leg0 vnRun
    obtain ⟨_, preVn⟩ := body_prefix _ _ vnRun
    have leg1 := allReplies_suffix (preVn ▸ leg0)
    obtain ⟨s1, midS1, s1Run, lrun⟩ := MBody.evalWith_bind_ok lrun
    have hs1 : (match nv with
        | scope_backend.NodeView.Sort l => do
          let ((i, _), copy1, t1) ← inductive.LevelCopy.level copy0 t0 l
          Result.ok (Sum.inl (t1, copy1, cache0, expr_ast.Node.Sort i))
        | scope_backend.NodeView.Const c empty =>
          (if empty then do
            let ua1 ← expr_ast.universe_args.UniverseArgs.new (alloc.vec.Vec.new U32)
            Result.ok (t0, copy0, ua1)
          else do
            let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t0
            let us ← scope_backend.Storage.const_universe_args s2 e0
            let i ← smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U32) us
            let out := alloc.vec.Vec.with_capacity U32 i
            let iter ← SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
              (ArrayT4.Insts.SmallvecArray U32) us
            let (t2, lc1, out1) ← inductive.copy_levels.go_loop iter t0 e0 copy0 cache0 c empty c empty us out
            let ua1 ← expr_ast.universe_args.UniverseArgs.new out1
            Result.ok (t2, lc1, ua1)) >>= fun x =>
          let (t1, lc, ua) := x
          Result.ok (Sum.inl (t1, lc, cache0, expr_ast.Node.Const c ua))
        | scope_backend.NodeView.App a b => do
          let (i, t1, copy1, cache1) ← inductive.copy_levels.go t0 a copy0 cache0
          let (i1, t2, copy2, cache2) ← inductive.copy_levels.go t1 b copy1 cache1
          Result.ok (Sum.inl (t2, copy2, cache2, expr_ast.Node.App i i1))
        | scope_backend.NodeView.Lam a b => do
          let (i, t1, copy1, cache1) ← inductive.copy_levels.go t0 a copy0 cache0
          let (i1, t2, copy2, cache2) ← inductive.copy_levels.go t1 b copy1 cache1
          Result.ok (Sum.inl (t2, copy2, cache2, expr_ast.Node.Lam i i1))
        | scope_backend.NodeView.Pi a b => do
          let (i, t1, copy1, cache1) ← inductive.copy_levels.go t0 a copy0 cache0
          let (i1, t2, copy2, cache2) ← inductive.copy_levels.go t1 b copy1 cache1
          Result.ok (Sum.inl (t2, copy2, cache2, expr_ast.Node.Pi i i1))
        | scope_backend.NodeView.Let a b c => do
          let (i, t1, copy1, cache1) ← inductive.copy_levels.go t0 a copy0 cache0
          let (i1, t2, copy2, cache2) ← inductive.copy_levels.go t1 b copy1 cache1
          let (i2, t3, copy3, cache3) ← inductive.copy_levels.go t2 c copy2 cache2
          Result.ok (Sum.inl (t3, copy3, cache3, expr_ast.Node.Let i i1 i2))
        | scope_backend.NodeView.Proj n i a => do
          let (i1, t1, copy1, cache1) ← inductive.copy_levels.go t0 a copy0 cache0
          Result.ok (Sum.inl (t1, copy1, cache1, expr_ast.Node.Proj n i i1))
        | _ => Result.ok (Sum.inr (e0, t0, copy0, cache0))) = .ok s1 ∧
        Sum.elim (fun p => CopyStoreOK p.1) (fun p => CopyStoreOK p.2.1) s1 ∧
        AllReplies (LegalReply pureClosures own) midS1 := by
        cases nv with
        | «Sort» l =>
          obtain ⟨⟨⟨i, b⟩, copy1, t1⟩, _, lvRun, s1Run⟩ := bind_body_ok s1Run
          have hlv := inductive.LevelCopy.level_src ht0.2.1 ht0.2.2 leg1 lvRun
          have ht1 := levelCopy_level_copy_wf _ _ _ _ hlv ht0
          obtain ⟨_, preLv⟩ := body_prefix _ _ lvRun
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective hfin
          exact ⟨bind_ok_of hlv rfl, ht1, allReplies_suffix (preLv ▸ leg1)⟩
        | Const c empty => dsimp only; exact copy_levels_go_const ht0 leg1 s1Run
        | App a b => dsimp only; exact copy_levels_go_binop ih ht0 leg1 s1Run
        | Lam a b => dsimp only; exact copy_levels_go_binop ih ht0 leg1 s1Run
        | Pi a b => dsimp only; exact copy_levels_go_binop ih ht0 leg1 s1Run
        | Let a b c =>
          dsimp only at s1Run ⊢
          obtain ⟨⟨i, t1, copy1, cache1⟩, mid1, c1, s1Run⟩ := MBody.evalWith_bind_ok s1Run
          obtain ⟨⟨_, pre1⟩, h1⟩ := ih () (t0, a, copy0, cache0) _ _ mid1 (MBody.evalWith_call_ok c1)
          obtain ⟨hsrc1, ht1⟩ := h1 ht0 leg1
          have leg2 := allReplies_suffix (pre1 ▸ leg1)
          obtain ⟨⟨i1, t2, copy2, cache2⟩, mid2, c2, s1Run⟩ := MBody.evalWith_bind_ok s1Run
          obtain ⟨⟨_, pre2⟩, h2⟩ := ih () (t1, b, copy1, cache1) _ _ mid2 (MBody.evalWith_call_ok c2)
          obtain ⟨hsrc2, ht2⟩ := h2 ht1 leg2
          have leg3 := allReplies_suffix (pre2 ▸ leg2)
          obtain ⟨⟨i2, t3, copy3, cache3⟩, mid3, c3, s1Run⟩ := MBody.evalWith_bind_ok s1Run
          obtain ⟨⟨_, pre3⟩, h3⟩ := ih () (t2, c, copy2, cache2) _ _ mid3 (MBody.evalWith_call_ok c3)
          obtain ⟨hsrc3, ht3⟩ := h3 ht2 leg3
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective hfin
          exact ⟨bind_ok_of hsrc1 (bind_ok_of hsrc2 (bind_ok_of hsrc3 rfl)), ht3,
            allReplies_suffix (pre3 ▸ leg3)⟩
        | Proj n i a =>
          dsimp only at s1Run ⊢
          obtain ⟨⟨i1, t1, copy1, cache1⟩, mid1, c1, s1Run⟩ := MBody.evalWith_bind_ok s1Run
          obtain ⟨⟨_, pre1⟩, h1⟩ := ih () (t0, a, copy0, cache0) _ _ mid1 (MBody.evalWith_call_ok c1)
          obtain ⟨hsrc1, ht1⟩ := h1 ht0 leg1
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective hfin
          exact ⟨bind_ok_of hsrc1 rfl, ht1, allReplies_suffix (pre1 ▸ leg1)⟩
        | _ =>
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok s1Run
          have hok := Result.ok_injective hfin
          exact ⟨hfin, hok ▸ ht0, leg1⟩
    obtain ⟨hs1Eq, hs1WF, legS1⟩ := hs1
    refine ⟨bind_ok_of hs0 (bind_ok_of hvn (bind_ok_of hs1Eq ?_)), ?_⟩
    · cases s1 with
      | inr p =>
        cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
        rfl
      | inl p =>
        obtain ⟨t2, copy1, cache1, n⟩ := p
        exact (copy_levels_go_tail hs1WF legS1 lrun).1
    · cases s1 with
      | inr p =>
        cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
        exact hs1WF
      | inl p =>
        obtain ⟨t2, copy1, cache1, n⟩ := p
        exact (copy_levels_go_tail hs1WF legS1 lrun).2

/-- A legal twin run of `inductive::copy_levels` agrees with the source equation. -/
theorem inductive.copy_levels_src {own : Option InputId} {t t' : term.Terms} {e : U32}
    {ps ls : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.copy_levels t e ps ls).eval
      (Twin.Body.Kernel.inductive.copy_levels t e ps ls).entry q = .ok ((r, t'), rest)) :
    inductive.copy_levels t e ps ls = .ok (r, t') := by
  rw [Twin.Body.Kernel.inductive.copy_levels.eq_body] at run
  let spec (_ : Unit) (p : term.Terms × U32 × Slice U32 × Slice U32) (cursor : Cursor pureSignature)
      (res : core.result.Result U32 (error_ast.Error error.Diagnostic) × term.Terms) (_ : Cursor pureSignature) :=
    CopyStoreOK p.1 → AllReplies (LegalReply pureClosures own) cursor →
      inductive.copy_levels p.1 p.2.1 p.2.2.1 p.2.2.2 = .ok res
  refine Body.mutual_spec (spec := spec) _ ?_ () (t, e, ps, ls) q (r, t') rest run
    ⟨terms, levels, levelMap⟩ legal
  intro _ ⟨t0, e0, ps0, ls0⟩ _ _ cursor res tail lrun ht0 leg0
  dsimp only at ht0 lrun ⊢
  unfold inductive.copy_levels
  by_cases hne : (Slice.len ps0 != Slice.len ls0) = true
  · rw [ite_eq_left hne]
    replace lrun := (evalWith_dite_pos hne).symm.trans lrun
    have hfin := (MBody.evalWith_lift_ok lrun).1
    obtain ⟨e1, he1, hfin⟩ := bind_eq_ok hfin
    cases Result.ok_injective hfin
    exact bind_ok_of he1 rfl
  · rw [ite_eq_right hne]
    replace lrun := (evalWith_dite_neg hne).symm.trans lrun
    obtain ⟨b, hb, lrun⟩ := bind_lift_ok lrun
    rw [hb, bind_ok]
    cases b with
    | true =>
      cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
      rfl
    | false =>
      obtain ⟨copy, hcopy, lrun⟩ := bind_lift_ok lrun
      obtain ⟨hm, hhm, lrun⟩ := bind_lift_ok lrun
      obtain ⟨⟨i2, t1, _, _⟩, _, gRun, lrun⟩ := bind_body_ok lrun
      have hg := inductive.copy_levels.go_src ht0.1 ht0.2.1 ht0.2.2 leg0 gRun
      cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
      exact bind_ok_of hcopy (bind_ok_of hhm (bind_ok_of hg rfl))

/-- A legal twin run of `inductive::Nested::instantiate_params_loop` agrees with the source equation. -/
theorem inductive.Nested.instantiate_params_loop_src {own : Option InputId}
    {iter : core.slice.iter.Iter U32} {inp out : parse.Input} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (terms : TermStoreWF inp.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.instantiate_params_loop iter inp e).eval
      (Twin.Body.Kernel.inductive.Nested.instantiate_params_loop iter inp e).entry q = .ok ((r, out), rest)) :
    inductive.Nested.instantiate_params_loop iter inp e = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.Nested.instantiate_params_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter U32 × parse.Input × U32) (cursor : Cursor pureSignature)
      (res : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input) (_ : Cursor pureSignature) :=
    TermStoreWF p.2.1.t.scope → AllReplies (LegalReply pureClosures own) cursor →
      inductive.Nested.instantiate_params_loop p.1 p.2.1 p.2.2 = .ok res
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, inp, e) q (r, out) rest run terms legal
  intro _ ⟨it, ip, e0⟩ calls ih cursor out0 tail lrun ht0 leg0
  dsimp only at ht0 lrun ⊢
  rw [inductive.Nested.instantiate_params_loop.eq_def]
  obtain ⟨⟨o, it1⟩, ho, lrun⟩ := bind_lift_ok lrun
  simp only [ho, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok lrun).1
    rfl
  | some p =>
    dsimp only at lrun ⊢
    obtain ⟨s, hs, lrun⟩ := bind_lift_ok lrun
    have hs' : s = ip.t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
      exact (Result.ok_injective hs).symm
    subst hs'
    obtain ⟨nv, _, vnRun, lrun⟩ := bind_body_ok lrun
    have hvn := scope_backend.Storage.view_node_src ht0.packed ht0.extra leg0 vnRun
    obtain ⟨_, pre1⟩ := body_prefix _ _ vnRun
    have leg1 := allReplies_suffix (pre1 ▸ leg0)
    rw [hs, bind_ok, hvn, bind_ok]
    cases nv with
    | Pi _ b =>
      obtain ⟨⟨e1, t1⟩, _, sRun, lrun⟩ := bind_body_ok lrun
      obtain ⟨hsub, ht1, _, _⟩ := term.Terms.subst_src ht0 leg1 sRun
      obtain ⟨_, pre2⟩ := body_prefix _ _ sRun
      have leg2 := allReplies_suffix (pre2 ▸ leg1)
      have hrec := ih () (it1, { ip with t := t1 }, e1) _ _ _ (MBody.evalWith_call_ok lrun) ht1 leg2
      exact bind_ok_of hsub hrec
    | _ =>
      have hfin := (MBody.evalWith_lift_ok lrun).1
      obtain ⟨e1, he1, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      exact bind_ok_of he1 rfl

/-- A legal twin run of `inductive::Nested::instantiate_params` agrees with the source equation. -/
theorem inductive.Nested.instantiate_params_src {own : Option InputId} {self : inductive.Nested}
    {inp out : parse.Input} {e : U32} {params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (terms : TermStoreWF inp.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.instantiate_params self inp e params).eval
      (Twin.Body.Kernel.inductive.Nested.instantiate_params self inp e params).entry q = .ok ((r, out), rest)) :
    inductive.Nested.instantiate_params self inp e params = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.Nested.instantiate_params.eq_body] at run
  unfold inductive.Nested.instantiate_params
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  rw [hiter, bind_ok]
  exact inductive.Nested.instantiate_params_loop_src terms legal run

end Leap.Host.Transfer
