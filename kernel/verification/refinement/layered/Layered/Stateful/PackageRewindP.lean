import LeapRefinement.Transfer.Twin.Storage
import LeapRefinement.Host.Twin.Bodies.L001_1
import LeapRefinement.Host.Twin.Bodies.L000_1
open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Transfer Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

set_option autoImplicit false

namespace Layered.Stateful

set_option hygiene false in
local macro "replay_arena_truncate_packed" kind:term " using " equation:ident : tactic => `(tactic| (
  dsimp only at run
  rw [$equation:ident] at run
  unfold verified_arena.Arena.truncate
  obtain ⟨_, base, run⟩ := body_bind_lift_ok run
  obtain ⟨length, len, run⟩ := body_bind_lift_ok run
  simp only [base, len, bind_ok]
  by_cases tailOnly : n ≥ length
  · rw [ite_eq_left tailOnly]
    simpa only [base, len, bind_ok] using (body_lift_ok ((body_dite_pos tailOnly).symm.trans run)).1
  rw [ite_eq_right tailOnly]
  replace run := (body_dite_neg tailOnly).symm.trans run
  by_cases isPrivate : s.private = true
  · rw [ite_eq_left isPrivate]
    exact (body_lift_ok ((body_dite_pos isPrivate).symm.trans run)).1
  rw [ite_eq_right isPrivate]
  replace run := (body_dite_neg isPrivate).symm.trans run
  obtain ⟨empty, test, run⟩ := body_bind_lift_ok run
  rw [test, bind_ok]
  by_cases isEmpty : empty = true
  · rw [ite_eq_left isEmpty]
    replace run := (body_dite_pos isEmpty).symm.trans run
    by_cases leased : s.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨_, _, borrow, run⟩ := body_bind_ok run
    rw [Leap.Host.Accessors.arc_exclusive_mut_transfer $kind legal borrow, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right isEmpty]
    exact (body_lift_ok ((body_dite_neg isEmpty).symm.trans run)).1))

theorem truncate_rollback_names_src {s : verified_arena.Arena (alloc.sync.Arc Str)}
    {out : Bool × verified_arena.Arena (alloc.sync.Arc Str)} {n : Usize} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.truncate.i3862369679.LeapRefinement.Host.Twin.Bodies.L000_1 s n
      b.eval b.entry q = .ok (out, rest)) :
    s.truncate n = .ok out := by
  replay_arena_truncate_packed .nameBase using Twin.Body.Kernel.verified_arena.Arena.truncate.i3862369679.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

theorem truncate_rollback_keys_src {s : verified_arena.Arena env.NameKey}
    {out : Bool × verified_arena.Arena env.NameKey} {n : Usize} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.truncate.i433173454.LeapRefinement.Host.Twin.Bodies.L000_1 s n
      b.eval b.entry q = .ok (out, rest)) :
    s.truncate n = .ok out := by
  replay_arena_truncate_packed .nameKeyBase using Twin.Body.Kernel.verified_arena.Arena.truncate.i433173454.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem remove_name_key_src
    {m : storage.Map env.NameKey U32} {key : env.NameKey}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × storage.Map env.NameKey U32}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i2353339105.LeapRefinement.Host.Twin.Bodies.L000_1 m key).eval
      (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i2353339105.LeapRefinement.Host.Twin.Bodies.L000_1 m key).entry q =
        ok (r, rest)) :
    storage.Map.remove env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Map.remove.i2353339105.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at h
  unfold storage.Map.remove
  dsimp only
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  cases s with
  | inr val => exact (body_lift_ok h).1
  | inl _ =>
    dsimp only
    obtain ⟨b1, mid1, hck, h⟩ := body_bind_ok h
    rw [Leap.Host.Accessors.mapContainsKey_NameKey_U32_Blanket_PairNameKeyU32 hfm hq hck, bind_ok]
    obtain ⟨p1, hp1⟩ := body_prefix _ _ hck
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq)
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1]
      replace h := (body_dite_pos hb1).symm.trans h
      obtain ⟨rem, hrem, h⟩ := body_bind_lift_ok h
      rw [hrem, bind_ok]
      obtain ⟨o, _, hgb, h⟩ := body_bind_ok h
      rw [Leap.Host.Accessors.mapGetBase_NameKey_U32_Blanket_PairNameKeyU32 hfm hq1 hgb, bind_ok]
      exact (body_lift_ok h).1
    · rw [ite_eq_right hb1]
      exact (body_lift_ok ((body_dite_neg hb1).symm.trans h)).1

private theorem remove_display_src
    {m : storage.Map (alloc.sync.Arc Str) U32} {key : alloc.sync.Arc Str}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × storage.Map (alloc.sync.Arc Str) U32}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3831448445.LeapRefinement.Host.Twin.Bodies.L000_1 m key).eval
      (Leap.Host.Twin.Body.Kernel.storage.Map.remove.i3831448445.LeapRefinement.Host.Twin.Bodies.L000_1 m key).entry q =
        ok (r, rest)) :
    storage.Map.remove
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key = ok r := by
  exact Leap.Host.Transfer.storage.Map.remove.i3831448445_src hfm hq h

structure RewindReads (e : env.Environment) : Prop where
  names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names.base
  keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys.base
  displays : ∀ fm, e.name_map.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  intern : ∀ fm, e.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  compact : e.compact_name_intern = none

private noncomputable def removeDisplay (e : env.Environment) (display : alloc.sync.Arc Str) (b : Bool) :
    Result env.Environment :=
  if b then do
    let (m, back) ← env.Environment.name_map_mut e
    let (_, m') ← storage.Map.remove
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m display
    ok (back m')
  else ok e

private theorem rewind_loop_source {it : core.ops.range.Range Usize} {e out : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (reads : RewindReads e) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let body := Twin.Body.Kernel.env.Environment.rewind_package_names_loop0 it e
      body.eval body.entry q = .ok (out, rest)) :
    env.Environment.rewind_package_names_loop0 it e = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.env.Environment.rewind_package_names_loop0.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × env.Environment)
      (start : Cursor pureSignature) (value : env.Environment) (_ : Cursor pureSignature) :=
    RewindReads p.2 → AllReplies (LegalReply pureClosures own) start →
      env.Environment.rewind_package_names_loop0 p.1 p.2 = .ok value
  refine Body.mutual_spec (spec := spec) _ ?_ () (it, e) q out rest run reads legal
  intro _ ⟨iter, cur⟩ calls ih start value finish localRun wf leg
  obtain ⟨⟨o, iter'⟩, step, localRun⟩ := bind_lift_ok localRun
  dsimp only
  rw [env.Environment.rewind_package_names_loop0, step, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok localRun).1
  | some i =>
    obtain ⟨display, _, index, localRun⟩ := bind_body_ok localRun
    have read := arena_index_transfer .ArcStr wf.names leg index
    obtain ⟨_, pre⟩ := body_prefix _ _ index
    have leg1 := allReplies_suffix (pre ▸ leg)
    obtain ⟨_, clone, localRun⟩ := bind_lift_ok localRun
    cases Result.ok_injective clone
    obtain ⟨_, deref, localRun⟩ := bind_lift_ok localRun
    cases Result.ok_injective deref
    obtain ⟨found, _, get, localRun⟩ := bind_body_ok localRun
    have lookup := mapGet_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 wf.displays leg1 get
    obtain ⟨_, pre1⟩ := body_prefix _ _ get
    have leg2 := allReplies_suffix (pre1 ▸ leg1)
    obtain ⟨_, cast, localRun⟩ := bind_lift_ok localRun
    cases Result.ok_injective cast
    obtain ⟨b, test, localRun⟩ := bind_lift_ok localRun
    obtain ⟨next, mid, update, localRun⟩ := MBody.evalWith_bind_ok localRun
    have remove : removeDisplay cur display b = .ok next ∧ RewindReads next ∧
        AllReplies (LegalReply pureClosures own) mid := by
      unfold removeDisplay
      by_cases yes : b = true
      · replace update := (evalWith_dite_pos yes).symm.trans update
        obtain ⟨⟨m, back⟩, borrow, update⟩ := bind_lift_ok update
        obtain ⟨⟨_, m'⟩, _, rm, update⟩ := bind_body_ok update
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok update
        cases Result.ok_injective eq
        rw [ite_eq_left yes, borrow, bind_ok]
        unfold env.Environment.name_map_mut at borrow
        obtain ⟨⟨_, _⟩, _, borrow⟩ := bind_eq_ok borrow
        obtain ⟨⟨_, _⟩, arc, borrow⟩ := bind_eq_ok borrow
        unfold alloc.sync.Arc.make_mut at arc
        cases Result.ok_injective arc
        cases Result.ok_injective borrow
        have src := remove_display_src wf.displays leg2 rm
        obtain ⟨_, cut⟩ := body_prefix _ _ rm
        exact ⟨by dsimp only [alloc.sync.Arc.clone] at src ⊢; simp only [Aeneas.Std.uncurry_apply_pair, src, bind_ok], ⟨wf.names, wf.keys,
          fun fm h => wf.displays fm ((map_remove_flat src).symm.trans h), wf.intern, wf.compact⟩,
          allReplies_suffix (cut ▸ leg2)⟩
      · replace update := (evalWith_dite_neg yes).symm.trans update
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok update
        cases Result.ok_injective eq
        exact ⟨ite_eq_right yes, wf, leg2⟩
    obtain ⟨updateSrc, nextWF, leg3⟩ := remove
    have active : core.option.Option.is_none next.compact_name_intern = true := by
      rw [nextWF.compact]; rfl
    replace localRun := (evalWith_dite_pos active).symm.trans localRun
    obtain ⟨key, _, keyRun, localRun⟩ := bind_body_ok localRun
    have keySrc := arena_index_transfer .NameKey nextWF.keys leg3 keyRun
    obtain ⟨_, pre3⟩ := body_prefix _ _ keyRun
    have leg4 := allReplies_suffix (pre3 ▸ leg3)
    obtain ⟨⟨_, m'⟩, _, rm, localRun⟩ := bind_body_ok localRun
    have rmSrc := remove_name_key_src nextWF.intern leg4 rm
    obtain ⟨_, pre4⟩ := body_prefix _ _ rm
    have leg5 := allReplies_suffix (pre4 ▸ leg4)
    have wf' : RewindReads { next with name_intern := m' } :=
      ⟨nextWF.names, nextWF.keys, nextWF.displays,
        fun fm h => nextWF.intern fm ((map_remove_flat rmSrc).symm.trans h), nextWF.compact⟩
    have tail := ih () (iter', { next with name_intern := m' }) _ _ _
      (MBody.evalWith_call_ok localRun) wf' leg5
    dsimp only [alloc.sync.Arc.clone, alloc.sync.Arc.deref] at read lookup test keySrc rmSrc ⊢
    simp only [Aeneas.Std.uncurry_apply_pair]
    erw [read, bind_ok]
    simp only [lift, bind_ok, lookup, test]
    unfold removeDisplay at updateSrc
    erw [updateSrc, bind_ok, ite_eq_left active, keySrc, bind_ok, rmSrc, bind_ok]
    simpa only [Aeneas.Std.uncurry_apply_pair] using tail

/-- The generated rewind reads only the two name arenas and the backing maps.
The final truncations consume legal replies after the entire suffix loop. -/
theorem rewind_package_names_source {e out : env.Environment} {len : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (reads : RewindReads e) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let body := Twin.Body.Kernel.env.Environment.rewind_package_names e len
      body.eval body.entry q = .ok (out, rest)) :
    env.Environment.rewind_package_names e len = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.env.Environment.rewind_package_names.eq_body] at run
  unfold env.Environment.rewind_package_names
  obtain ⟨i, size, run⟩ := body_bind_lift_ok run
  rw [size, bind_ok]
  by_cases same : i = len
  · rw [ite_eq_left same]
    exact (body_lift_ok ((body_dite_pos same).symm.trans run)).1
  rw [ite_eq_right same]
  replace run := (body_dite_neg same).symm.trans run
  obtain ⟨stop, sizeAgain, run⟩ := body_bind_lift_ok run
  obtain ⟨mid, _, loopRun, run⟩ := body_bind_ok run
  have source := rewind_loop_source reads legal loopRun
  obtain ⟨_, pre⟩ := body_prefix _ _ loopRun
  have legal₁ := allReplies_suffix (pre ▸ legal)
  obtain ⟨table, rebuild, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨b, names⟩, _, cutNames, run⟩ := body_bind_ok run
  obtain ⟨_, pre₁⟩ := body_prefix _ _ cutNames
  have legal₂ := allReplies_suffix (pre₁ ▸ legal₁)
  obtain ⟨_, check, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _⟩, _, cutKeys, run⟩ := body_bind_ok run
  rw [Result.ok_injective (sizeAgain.symm.trans size)] at source
  rw [bind_ok, source, bind_ok, rebuild, bind_ok, truncate_rollback_names_src legal₁ cutNames, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [check, bind_ok, truncate_rollback_keys_src legal₂ cutKeys, bind_ok]
  simpa only [Aeneas.Std.uncurry_apply_pair] using (body_lift_ok run).1

end Layered.Stateful
