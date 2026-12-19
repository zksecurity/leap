module

public import LeapRefinement.Transfer.Twin.ProjectionReplay
public import LeapRefinement.Transfer.Twin.TermLevels

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms

namespace Leap.Host.Transfer

/-- Intern the parameter levels and return the updated term store. -/
theorem term.Terms.param_levels_src {self : term.Terms} {ps : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : alloc.vec.Vec U32 × term.Terms}
    (levels : ArenaWF self.u.levels)
    (levelMap : ∀ fm, self.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.param_levels self ps).eval
      (Twin.Body.Kernel.term.Terms.param_levels self ps).entry q = .ok (out, rest)) :
    self.param_levels ps = .ok out := by
  rw [Twin.Body.Kernel.term.Terms.param_levels.eq_body] at run
  rw [term.Terms.param_levels.eq_def]
  obtain ⟨⟨_, _⟩, _, params, run⟩ := body_bind_ok run
  rw [term.Universes.param_levels_src levels levelMap legal params, bind_ok]
  exact (body_lift_ok run).1

/-- A legal twin run computes the inductive block header and returns the same updated input. -/
theorem inductive.block_header_src {s out : parse.Input} {inds : Slice inductive.Ind}
    {r : core.result.Result inductive.BlockHeader (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF s.t.u.levels)
    (levelMap : ∀ fm, s.t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.block_header s inds).eval
      (Twin.Body.Kernel.inductive.block_header s inds).entry q = .ok ((r, out), rest)) :
    inductive.block_header s inds = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.block_header.eq_body] at run
  rw [inductive.block_header.eq_def]
  obtain ⟨empty, checked, run⟩ := body_bind_lift_ok run
  rw [checked, bind_ok]
  by_cases noFormers : empty = true
  · rw [ite_eq_left noFormers]
    exact (body_lift_ok ((body_dite_pos noFormers).symm.trans run)).1
  rw [ite_eq_right noFormers]
  replace run := (body_dite_neg noFormers).symm.trans run
  iterate 3
    obtain ⟨_, pureStep, run⟩ := body_bind_lift_ok run
    rw [pureStep, bind_ok]
  obtain ⟨first, index, run⟩ := body_bind_lift_ok run
  rw [index, bind_ok]
  obtain ⟨again, secondIndex, run⟩ := body_bind_lift_ok run
  have same := Result.ok_injective (secondIndex.symm.trans index)
  subst again
  rw [bind_ok]
  obtain ⟨_, cloned, run⟩ := body_bind_lift_ok run
  rw [cloned, bind_ok]
  dsimp only
  obtain ⟨⟨_, _⟩, _, params, run⟩ := body_bind_ok run
  rw [term.Terms.param_levels_src levels levelMap legal params, bind_ok]
  exact (body_lift_ok run).1

private abbrev LevelStoreOK (t : term.Terms) : Prop :=
  ArenaWF t.u.levels ∧
  (∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

private theorem terms_level_wf {self next : term.Terms} {n : level_ast.Univ} {index : U32}
    (hok : LevelStoreOK self) (h : term.Terms.level self n = ok (index, next)) :
    LevelStoreOK next := by
  unfold term.Terms.level at h
  obtain ⟨⟨_, _⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact term.Universes.level_wf hok.1 hok.2 hu

private theorem levelCopy_mk_max_wf {self self' : inductive.LevelCopy} {t t' : term.Terms}
    {l1 l2 out : U32} (hok : LevelStoreOK t)
    (h : inductive.LevelCopy.mk_max self t l1 l2 = ok (out, self', t')) :
    LevelStoreOK t' := by
  unfold inductive.LevelCopy.mk_max at h
  obtain ⟨⟨b1, k1⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨b2, k2⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsOut : ∀ v, s = Sum.inr v → v.2.2 = t := by
    intro v hv
    subst hv
    split at hs
    · obtain ⟨b3, _, hs⟩ := bind_eq_ok hs
      split at hs
      · split at hs <;> (cases Result.ok_injective hs; rfl)
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  cases s with
  | inr v =>
    have hv := Result.ok_injective h
    have ht : t' = v.2.2 := congrArg (fun p => p.2.2) hv.symm
    rw [ht, hsOut v rfl]
    exact hok
  | inl _ =>
    dsimp only at h
    obtain ⟨b3, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact hok
    · obtain ⟨b4, _, h⟩ := bind_eq_ok h
      split at h
      · cases Result.ok_injective h; exact hok
      · obtain ⟨b5, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact hok
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨u, _, h⟩ := bind_eq_ok h
          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
          have hs1Out : ∀ v, s1 = Sum.inr v → v.2.2 = t := by
            intro v hv
            subst hv
            cases u with
            | Max x y =>
              dsimp only at hs1
              obtain ⟨b6, _, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · cases Result.ok_injective hs1; rfl
              · obtain ⟨b7, _, hs1⟩ := bind_eq_ok hs1
                split at hs1
                · cases Result.ok_injective hs1; rfl
                · cases Result.ok_injective hs1
            | _ => cases Result.ok_injective hs1
          cases s1 with
          | inr v =>
            have hv := Result.ok_injective h
            have ht : t' = v.2.2 := congrArg (fun p => p.2.2) hv.symm
            rw [ht, hs1Out v rfl]
            exact hok
          | inl _ =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨u1, _, h⟩ := bind_eq_ok h
            obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
            have hs2Out : ∀ v, s2 = Sum.inr v → v.2.2 = t := by
              intro v hv
              subst hv
              cases u1 with
              | Max x y =>
                dsimp only at hs2
                obtain ⟨b6, _, hs2⟩ := bind_eq_ok hs2
                split at hs2
                · cases Result.ok_injective hs2; rfl
                · obtain ⟨b7, _, hs2⟩ := bind_eq_ok hs2
                  split at hs2
                  · cases Result.ok_injective hs2; rfl
                  · cases Result.ok_injective hs2
              | _ => cases Result.ok_injective hs2
            cases s2 with
            | inr v =>
              have hv := Result.ok_injective h
              have ht : t' = v.2.2 := congrArg (fun p => p.2.2) hv.symm
              rw [ht, hs2Out v rfl]
              exact hok
            | inl _ =>
              dsimp only at h
              obtain ⟨b6, _, h⟩ := bind_eq_ok h
              split at h
              · split at h <;> (cases Result.ok_injective h; exact hok)
              · obtain ⟨⟨l11, t1⟩, hlev, h⟩ := bind_eq_ok h
                simp only [Aeneas.Std.uncurry_apply_pair] at h
                cases Result.ok_injective h
                exact terms_level_wf hok hlev

private theorem levelCopy_mk_imax_wf {self self' : inductive.LevelCopy} {t t' : term.Terms}
    {l1 l2 out : U32} (hok : LevelStoreOK t)
    (h : inductive.LevelCopy.mk_imax self t l1 l2 = ok (out, self', t')) :
    LevelStoreOK t' := by
  unfold inductive.LevelCopy.mk_imax at h
  obtain ⟨⟨b, self1⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · exact levelCopy_mk_max_wf hok h
  · obtain ⟨b1, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact hok
    · obtain ⟨⟨b11, k1⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨b2, _, h⟩ := bind_eq_ok h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      have hsOut : ∀ v, s = Sum.inr v → v.2.2 = t := by
        intro v hv
        subst hv
        split at hs
        · split at hs
          · cases Result.ok_injective hs; rfl
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      cases s with
      | inr v =>
        have hv := Result.ok_injective h
        have ht : t' = v.2.2 := congrArg (fun p => p.2.2) hv.symm
        rw [ht, hsOut v rfl]
        exact hok
      | inl _ =>
        dsimp only at h
        obtain ⟨b3, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact hok
        · obtain ⟨⟨l21, t1⟩, hlev, h⟩ := bind_eq_ok h
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          cases Result.ok_injective h
          exact terms_level_wf hok hlev

private theorem bind_ok_with {α β : Type} {P : Prop} {f : Result α} {g : α → Result β} {a : α} {b : β}
    (hf : f = ok a ∧ P) (hg : P → g a = ok b) : Aeneas.Std.bind f g = ok b := by
  rw [hf.1, bind_ok]; exact hg hf.2

/-- A legal twin run of `LevelCopy::mk_max` (`inductive.rs:142-171`) gives the source equation. -/
theorem inductive.LevelCopy.mk_max_src {self : inductive.LevelCopy} {t : term.Terms} {l1 l2 : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.LevelCopy.mk_max self t l1 l2).eval
      (Twin.Body.Kernel.inductive.LevelCopy.mk_max self t l1 l2).entry q = .ok (out, rest)) :
    inductive.LevelCopy.mk_max self t l1 l2 = .ok out := by
  rw [Twin.Body.Kernel.inductive.LevelCopy.mk_max.eq_body] at run
  unfold inductive.LevelCopy.mk_max
  obtain ⟨⟨b1, k1⟩, mid1, hoff1, run⟩ := body_bind_ok run
  rw [inductive.offset_src levels.base legal hoff1, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨p1, hp1⟩ := body_prefix _ _ hoff1
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ legal)
  obtain ⟨⟨b2, k2⟩, mid2, hoff2, run⟩ := body_bind_ok run
  rw [inductive.offset_src levels.base hq1 hoff2, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨p2, hp2⟩ := body_prefix _ _ hoff2
  have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hp2 ▸ hq1)
  obtain ⟨b, mid3, hiz0, run⟩ := body_bind_ok run
  rw [inductive.is_zero_src levels.base hq2 hiz0, bind_ok]
  obtain ⟨p3, hp3⟩ := body_prefix _ _ hiz0
  have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hp3 ▸ hq2)
  obtain ⟨s, midS, sRun, run⟩ := body_bind_ok run
  have ⟨hsEq, hqS⟩ :
      (if b = true then do
          let b3 ← inductive.is_zero t b2
          if b3 = true then
            if k1 ≥ k2 then ok (Sum.inr (l1, self, t)) else ok (Sum.inr (l2, self, t))
          else ok (Sum.inl ())
        else ok (Sum.inl ())) = ok s ∧
      AllReplies (LegalReply pureClosures own) midS := by
    by_cases hb : b = true
    · rw [ite_eq_left hb]
      replace sRun := (body_dite_pos hb).symm.trans sRun
      obtain ⟨b3, midB3, hiz3, sRun⟩ := body_bind_ok sRun
      rw [inductive.is_zero_src levels.base hq3 hiz3, bind_ok]
      obtain ⟨pB3, hpB3⟩ := body_prefix _ _ hiz3
      have hqB3 : AllReplies (LegalReply pureClosures own) midB3 := allReplies_suffix (hpB3 ▸ hq3)
      obtain ⟨hs', hmidS⟩ := body_lift_ok sRun
      exact ⟨hs', hmidS ▸ hqB3⟩
    · rw [ite_eq_right hb]
      replace sRun := (body_dite_neg hb).symm.trans sRun
      obtain ⟨hs', hmidS⟩ := body_lift_ok sRun
      exact ⟨hs', hmidS ▸ hq3⟩
  rw [hsEq, bind_ok]
  cases s with
  | inr val => exact (body_lift_ok run).1
  | inl _ =>
    dsimp only
    obtain ⟨b3, midEq, hslEq, run⟩ := body_bind_ok run
    rw [nested_key.same_level_src levels.base hqS hslEq, bind_ok]
    obtain ⟨pEq, hpEq⟩ := body_prefix _ _ hslEq
    have hqEq : AllReplies (LegalReply pureClosures own) midEq := allReplies_suffix (hpEq ▸ hqS)
    by_cases heq : b3 = true
    · rw [ite_eq_left heq]
      exact (body_lift_ok ((body_dite_pos heq).symm.trans run)).1
    · rw [ite_eq_right heq]
      replace run := (body_dite_neg heq).symm.trans run
      obtain ⟨b4, mid4, hiz1, run⟩ := body_bind_ok run
      rw [inductive.is_zero_src levels.base hqEq hiz1, bind_ok]
      obtain ⟨p4, hp4⟩ := body_prefix _ _ hiz1
      have hq4 : AllReplies (LegalReply pureClosures own) mid4 := allReplies_suffix (hp4 ▸ hqEq)
      by_cases hb4 : b4 = true
      · rw [ite_eq_left hb4]
        exact (body_lift_ok ((body_dite_pos hb4).symm.trans run)).1
      · rw [ite_eq_right hb4]
        replace run := (body_dite_neg hb4).symm.trans run
        obtain ⟨b5, mid5, hiz2, run⟩ := body_bind_ok run
        rw [inductive.is_zero_src levels.base hq4 hiz2, bind_ok]
        obtain ⟨p5, hp5⟩ := body_prefix _ _ hiz2
        have hq5 : AllReplies (LegalReply pureClosures own) mid5 := allReplies_suffix (hp5 ▸ hq4)
        by_cases hb5 : b5 = true
        · rw [ite_eq_left hb5]
          exact (body_lift_ok ((body_dite_pos hb5).symm.trans run)).1
        · rw [ite_eq_right hb5]
          replace run := (body_dite_neg hb5).symm.trans run
          obtain ⟨i, hi, run⟩ := body_bind_lift_ok run
          rw [hi, bind_ok]
          obtain ⟨u, mid6, hidx1, run⟩ := body_bind_ok run
          have hidx1' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              level_ast.Univ.Insts.Leap_kernelStoragePageRecord t.u.levels i = ok u :=
            Leap.Host.Accessors.arena_index_transfer .Univ levels.base hq5 hidx1
          rw [hidx1', bind_ok]
          obtain ⟨p6, hp6⟩ := body_prefix _ _ hidx1
          have hq6 : AllReplies (LegalReply pureClosures own) mid6 := allReplies_suffix (hp6 ▸ hq5)
          obtain ⟨s1, midS1, s1Run, run⟩ := body_bind_ok run
          refine bind_ok_with (a := s1) (P := AllReplies (LegalReply pureClosures own) midS1) ?_ (fun hqS1 => ?_)
          · cases u with
            | Max x y =>
              dsimp only
              obtain ⟨b6, midB6, hsl6, s1Run⟩ := body_bind_ok s1Run
              rw [nested_key.same_level_src levels.base hq6 hsl6, bind_ok]
              obtain ⟨pB6, hpB6⟩ := body_prefix _ _ hsl6
              have hqB6 : AllReplies (LegalReply pureClosures own) midB6 := allReplies_suffix (hpB6 ▸ hq6)
              by_cases hb6 : b6 = true
              · rw [ite_eq_left hb6]
                obtain ⟨hs1', hmidS1⟩ := body_lift_ok ((body_dite_pos hb6).symm.trans s1Run)
                exact ⟨hs1', hmidS1 ▸ hqB6⟩
              · rw [ite_eq_right hb6]
                replace s1Run := (body_dite_neg hb6).symm.trans s1Run
                obtain ⟨b7, midB7, hsl7, s1Run⟩ := body_bind_ok s1Run
                rw [nested_key.same_level_src levels.base hqB6 hsl7, bind_ok]
                obtain ⟨pB7, hpB7⟩ := body_prefix _ _ hsl7
                have hqB7 : AllReplies (LegalReply pureClosures own) midB7 := allReplies_suffix (hpB7 ▸ hqB6)
                obtain ⟨hs1', hmidS1⟩ := body_lift_ok s1Run
                exact ⟨hs1', hmidS1 ▸ hqB7⟩
            | _ =>
              dsimp only
              obtain ⟨hs1', hmidS1⟩ := body_lift_ok s1Run
              exact ⟨hs1', hmidS1 ▸ hq6⟩
          · cases s1 with
            | inr val => exact (body_lift_ok run).1
            | inl _ =>
              dsimp only
              obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
              rw [hi1, bind_ok]
              obtain ⟨u1, mid7, hidx2, run⟩ := body_bind_ok run
              have hidx2' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                  level_ast.Univ.Insts.Leap_kernelStoragePageRecord t.u.levels i1 = ok u1 :=
                Leap.Host.Accessors.arena_index_transfer .Univ levels.base hqS1 hidx2
              rw [hidx2', bind_ok]
              obtain ⟨p7, hp7⟩ := body_prefix _ _ hidx2
              have hq7 : AllReplies (LegalReply pureClosures own) mid7 := allReplies_suffix (hp7 ▸ hqS1)
              obtain ⟨s2, midS2, s2Run, run⟩ := body_bind_ok run
              refine bind_ok_with (a := s2) (P := AllReplies (LegalReply pureClosures own) midS2) ?_ (fun hqS2 => ?_)
              · cases u1 with
                | Max x y =>
                  dsimp only
                  obtain ⟨b6, midB6, hsl6, s2Run⟩ := body_bind_ok s2Run
                  rw [nested_key.same_level_src levels.base hq7 hsl6, bind_ok]
                  obtain ⟨pB6, hpB6⟩ := body_prefix _ _ hsl6
                  have hqB6 : AllReplies (LegalReply pureClosures own) midB6 := allReplies_suffix (hpB6 ▸ hq7)
                  by_cases hb6 : b6 = true
                  · rw [ite_eq_left hb6]
                    obtain ⟨hs2', hmidS2⟩ := body_lift_ok ((body_dite_pos hb6).symm.trans s2Run)
                    exact ⟨hs2', hmidS2 ▸ hqB6⟩
                  · rw [ite_eq_right hb6]
                    replace s2Run := (body_dite_neg hb6).symm.trans s2Run
                    obtain ⟨b7, midB7, hsl7, s2Run⟩ := body_bind_ok s2Run
                    rw [nested_key.same_level_src levels.base hqB6 hsl7, bind_ok]
                    obtain ⟨pB7, hpB7⟩ := body_prefix _ _ hsl7
                    have hqB7 : AllReplies (LegalReply pureClosures own) midB7 := allReplies_suffix (hpB7 ▸ hqB6)
                    obtain ⟨hs2', hmidS2⟩ := body_lift_ok s2Run
                    exact ⟨hs2', hmidS2 ▸ hqB7⟩
                | _ =>
                  dsimp only
                  obtain ⟨hs2', hmidS2⟩ := body_lift_ok s2Run
                  exact ⟨hs2', hmidS2 ▸ hq7⟩
              · cases s2 with
                | inr val => exact (body_lift_ok run).1
                | inl _ =>
                  dsimp only
                  obtain ⟨b6, mid8, hslBase, run⟩ := body_bind_ok run
                  rw [nested_key.same_level_src levels.base hqS2 hslBase, bind_ok]
                  obtain ⟨p8, hp8⟩ := body_prefix _ _ hslBase
                  have hq8 : AllReplies (LegalReply pureClosures own) mid8 := allReplies_suffix (hp8 ▸ hqS2)
                  by_cases hb12 : b6 = true
                  · rw [ite_eq_left hb12]
                    exact (body_lift_ok ((body_dite_pos hb12).symm.trans run)).1
                  · rw [ite_eq_right hb12]
                    replace run := (body_dite_neg hb12).symm.trans run
                    obtain ⟨⟨l11, t1⟩, _, hlev, run⟩ := body_bind_ok run
                    rw [term.Terms.level_src levels levelMap hq8 hlev, bind_ok]
                    exact (body_lift_ok run).1

/-- A legal twin run of `LevelCopy::mk_imax` (`inductive.rs:174-189`) gives the source equation. -/
theorem inductive.LevelCopy.mk_imax_src {self : inductive.LevelCopy} {t : term.Terms} {l1 l2 : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.LevelCopy.mk_imax self t l1 l2).eval
      (Twin.Body.Kernel.inductive.LevelCopy.mk_imax self t l1 l2).entry q = .ok (out, rest)) :
    inductive.LevelCopy.mk_imax self t l1 l2 = .ok out := by
  rw [Twin.Body.Kernel.inductive.LevelCopy.mk_imax.eq_body] at run
  unfold inductive.LevelCopy.mk_imax
  obtain ⟨⟨b, self1⟩, mid1, hnz, run⟩ := body_bind_ok run
  rw [inductive.LevelCopy.is_not_zero_src levels.base legal hnz, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨p1, hp1⟩ := body_prefix _ _ hnz
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ legal)
  by_cases hb : b = true
  · rw [ite_eq_left hb]
    exact inductive.LevelCopy.mk_max_src levels levelMap hq1 ((body_dite_pos hb).symm.trans run)
  · rw [ite_eq_right hb]
    replace run := (body_dite_neg hb).symm.trans run
    obtain ⟨b1, mid2, hiz1, run⟩ := body_bind_ok run
    rw [inductive.is_zero_src levels.base hq1 hiz1, bind_ok]
    obtain ⟨p2, hp2⟩ := body_prefix _ _ hiz1
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hp2 ▸ hq1)
    by_cases hb1 : b1 = true
    · rw [ite_eq_left hb1]
      exact (body_lift_ok ((body_dite_pos hb1).symm.trans run)).1
    · rw [ite_eq_right hb1]
      replace run := (body_dite_neg hb1).symm.trans run
      obtain ⟨⟨b11, k1⟩, mid3, hoff, run⟩ := body_bind_ok run
      rw [inductive.offset_src levels.base hq2 hoff, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨p3, hp3⟩ := body_prefix _ _ hoff
      have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hp3 ▸ hq2)
      obtain ⟨b2, mid4, hiz2, run⟩ := body_bind_ok run
      rw [inductive.is_zero_src levels.base hq3 hiz2, bind_ok]
      obtain ⟨p4, hp4⟩ := body_prefix _ _ hiz2
      have hq4 : AllReplies (LegalReply pureClosures own) mid4 := allReplies_suffix (hp4 ▸ hq3)
      obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
      rw [hs, bind_ok]
      cases s with
      | inr val => exact (body_lift_ok run).1
      | inl val =>
        dsimp only
        obtain ⟨b3, mid5, hslEq, run⟩ := body_bind_ok run
        rw [nested_key.same_level_src levels.base hq4 hslEq, bind_ok]
        obtain ⟨p5, hp5⟩ := body_prefix _ _ hslEq
        have hq5 : AllReplies (LegalReply pureClosures own) mid5 := allReplies_suffix (hp5 ▸ hq4)
        by_cases heq : b3 = true
        · rw [ite_eq_left heq]
          exact (body_lift_ok ((body_dite_pos heq).symm.trans run)).1
        · rw [ite_eq_right heq]
          replace run := (body_dite_neg heq).symm.trans run
          obtain ⟨⟨l21, t1⟩, _, hlev, run⟩ := body_bind_ok run
          rw [term.Terms.level_src levels levelMap hq5 hlev, bind_ok]
          exact (body_lift_ok run).1

/-- A legal twin run of `LevelCopy::level` (`inductive.rs:97-124`) gives the source equation, threading the
interned universe arena and map invariants through recursive child copies and `mk_max`/`mk_imax`. -/
theorem inductive.LevelCopy.level_src {self : inductive.LevelCopy} {t : term.Terms} {l : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : (U32 × Bool) × inductive.LevelCopy × term.Terms}
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.LevelCopy.level self t l).eval
      (Twin.Body.Kernel.inductive.LevelCopy.level self t l).entry q = .ok (out, rest)) :
    inductive.LevelCopy.level self t l = .ok out := by
  rw [Twin.Body.Kernel.inductive.LevelCopy.level.eq_body] at run
  let spec : (u : Unit) → (inductive.LevelCopy × term.Terms × U32) →
      Cursor pureSignature → ((U32 × Bool) × inductive.LevelCopy × term.Terms) →
      Cursor pureSignature → Prop :=
    fun _ p q0 w0 mid0 =>
      (∃ used, q0 = used ++ mid0) ∧
      (LevelStoreOK p.2.1 → AllReplies (LegalReply pureClosures own) q0 →
        inductive.LevelCopy.level p.1 p.2.1 p.2.2 = ok w0 ∧ LevelStoreOK w0.2.2)
  refine ((Body.mutual_spec (spec := spec) _ ?_ () (self, t, l) q out rest run).2
    ⟨levels, levelMap⟩ legal).1
  intro _ ⟨self0, t0, l0⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hok hq0
  dsimp only at hrun hok ⊢
  rw [inductive.LevelCopy.level]
  obtain ⟨o, ho, hrun⟩ := bind_lift_ok hrun
  rw [ho, bind_ok]
  cases o with
  | some val =>
    have hd := (MBody.evalWith_lift_ok hrun).1
    exact ⟨hd, by cases Result.ok_injective hd; exact hok⟩
  | none =>
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    obtain ⟨u, midU, hidx, hrun⟩ := bind_body_ok hrun
    have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        level_ast.Univ.Insts.Leap_kernelStoragePageRecord t0.u.levels i = ok u :=
      Leap.Host.Accessors.arena_index_transfer .Univ hok.1.base hq0 hidx
    obtain ⟨pU, hpU⟩ := body_prefix _ _ hidx
    have hqU : AllReplies (LegalReply pureClosures own) midU := allReplies_suffix (hpU ▸ hq0)
    rw [hi, bind_ok, hidx', bind_ok]
    cases u with
    | Zero =>
      have hd := (MBody.evalWith_lift_ok hrun).1
      refine ⟨hd, ?_⟩
      obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
      simp only [Aeneas.Std.uncurry_apply_pair] at hd'
      cases Result.ok_injective hd'
      exact hok
    | Param a =>
      have hd := (MBody.evalWith_lift_ok hrun).1
      refine ⟨hd, ?_⟩
      obtain ⟨_, _, hd'⟩ := bind_eq_ok hd
      obtain ⟨⟨o1, _⟩, _, hd'⟩ := bind_eq_ok hd'
      simp only [Aeneas.Std.uncurry_apply_pair] at hd'
      cases o1 with
      | none =>
        obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd'
        simp only [Aeneas.Std.uncurry_apply_pair] at hd'
        cases Result.ok_injective hd'
        exact hok
      | some _ =>
        obtain ⟨_, _, hd'⟩ := bind_eq_ok hd'
        obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd'
        simp only [Aeneas.Std.uncurry_apply_pair] at hd'
        cases Result.ok_injective hd'
        exact hok
    | Succ a =>
      obtain ⟨⟨⟨a1, replaced⟩, self1, t1⟩, mid1, hrec1, hrun⟩ := MBody.evalWith_bind_ok hrun
      have ⟨⟨p1, hp1⟩, h1⟩ := hcall () (self0, t0, a) midU ((a1, replaced), self1, t1) mid1
        (MBody.evalWith_call_ok hrec1)
      obtain ⟨h1eq, h1ok⟩ := h1 hok hqU
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hqU)
      dsimp only at h1eq hrun h1ok ⊢
      rw [h1eq, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      by_cases hrep : replaced = true
      · rw [ite_eq_left hrep]
        replace hrun := (evalWith_dite_pos hrep).symm.trans hrun
        obtain ⟨⟨i1, t2⟩, _, hlev, hrun⟩ := bind_body_ok hrun
        have hlev' := term.Terms.level_src h1ok.1 h1ok.2 hq1 hlev
        have h2ok := terms_level_wf h1ok hlev'
        rw [hlev', bind_ok]
        have hd := (MBody.evalWith_lift_ok hrun).1
        refine ⟨hd, ?_⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at hd
        obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
        simp only [Aeneas.Std.uncurry_apply_pair] at hd'
        cases Result.ok_injective hd'
        exact h2ok
      · rw [ite_eq_right hrep]
        replace hrun := (evalWith_dite_neg hrep).symm.trans hrun
        have hd := (MBody.evalWith_lift_ok hrun).1
        refine ⟨hd, ?_⟩
        obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
        simp only [Aeneas.Std.uncurry_apply_pair] at hd'
        cases Result.ok_injective hd'
        exact h1ok
    | Max a b =>
      obtain ⟨⟨⟨a1, ra⟩, self1, t1⟩, mid1, hrec1, hrun⟩ := MBody.evalWith_bind_ok hrun
      have ⟨⟨p1, hp1⟩, h1⟩ := hcall () (self0, t0, a) midU ((a1, ra), self1, t1) mid1
        (MBody.evalWith_call_ok hrec1)
      obtain ⟨h1eq, h1ok⟩ := h1 hok hqU
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hqU)
      obtain ⟨⟨⟨b1, rb⟩, self2, t2⟩, mid2, hrec2, hrun⟩ := MBody.evalWith_bind_ok hrun
      have ⟨⟨p2, hp2⟩, h2⟩ := hcall () (self1, t1, b) mid1 ((b1, rb), self2, t2) mid2
        (MBody.evalWith_call_ok hrec2)
      obtain ⟨h2eq, h2ok⟩ := h2 h1ok hq1
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hp2 ▸ hq1)
      dsimp only at h1eq h2eq hrun h2ok ⊢
      rw [h1eq, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [h2eq, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      by_cases hra : ra = true
      · rw [ite_eq_left hra]
        replace hrun := (evalWith_dite_pos hra).symm.trans hrun
        obtain ⟨⟨i1, self3, t3⟩, _, hmk, hrun⟩ := bind_body_ok hrun
        have hmk' := inductive.LevelCopy.mk_max_src h2ok.1 h2ok.2 hq2 hmk
        have h3ok := levelCopy_mk_max_wf h2ok hmk'
        rw [hmk', bind_ok]
        have hd := (MBody.evalWith_lift_ok hrun).1
        refine ⟨hd, ?_⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at hd
        obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
        simp only [Aeneas.Std.uncurry_apply_pair] at hd'
        cases Result.ok_injective hd'
        exact h3ok
      · rw [ite_eq_right hra]
        replace hrun := (evalWith_dite_neg hra).symm.trans hrun
        by_cases hrb : rb = true
        · rw [ite_eq_left hrb]
          replace hrun := (evalWith_dite_pos hrb).symm.trans hrun
          obtain ⟨⟨i1, self3, t3⟩, _, hmk, hrun⟩ := bind_body_ok hrun
          have hmk' := inductive.LevelCopy.mk_max_src h2ok.1 h2ok.2 hq2 hmk
          have h3ok := levelCopy_mk_max_wf h2ok hmk'
          rw [hmk', bind_ok]
          have hd := (MBody.evalWith_lift_ok hrun).1
          refine ⟨hd, ?_⟩
          simp only [Aeneas.Std.uncurry_apply_pair] at hd
          obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
          simp only [Aeneas.Std.uncurry_apply_pair] at hd'
          cases Result.ok_injective hd'
          exact h3ok
        · rw [ite_eq_right hrb]
          replace hrun := (evalWith_dite_neg hrb).symm.trans hrun
          have hd := (MBody.evalWith_lift_ok hrun).1
          refine ⟨hd, ?_⟩
          obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
          simp only [Aeneas.Std.uncurry_apply_pair] at hd'
          cases Result.ok_injective hd'
          exact h2ok
    | IMax a b =>
      obtain ⟨⟨⟨a1, ra⟩, self1, t1⟩, mid1, hrec1, hrun⟩ := MBody.evalWith_bind_ok hrun
      have ⟨⟨p1, hp1⟩, h1⟩ := hcall () (self0, t0, a) midU ((a1, ra), self1, t1) mid1
        (MBody.evalWith_call_ok hrec1)
      obtain ⟨h1eq, h1ok⟩ := h1 hok hqU
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hqU)
      obtain ⟨⟨⟨b1, rb⟩, self2, t2⟩, mid2, hrec2, hrun⟩ := MBody.evalWith_bind_ok hrun
      have ⟨⟨p2, hp2⟩, h2⟩ := hcall () (self1, t1, b) mid1 ((b1, rb), self2, t2) mid2
        (MBody.evalWith_call_ok hrec2)
      obtain ⟨h2eq, h2ok⟩ := h2 h1ok hq1
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hp2 ▸ hq1)
      dsimp only at h1eq h2eq hrun h2ok ⊢
      rw [h1eq, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [h2eq, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      by_cases hra : ra = true
      · rw [ite_eq_left hra]
        replace hrun := (evalWith_dite_pos hra).symm.trans hrun
        obtain ⟨⟨i1, self3, t3⟩, _, hmk, hrun⟩ := bind_body_ok hrun
        have hmk' := inductive.LevelCopy.mk_imax_src h2ok.1 h2ok.2 hq2 hmk
        have h3ok := levelCopy_mk_imax_wf h2ok hmk'
        rw [hmk', bind_ok]
        have hd := (MBody.evalWith_lift_ok hrun).1
        refine ⟨hd, ?_⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at hd
        obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
        simp only [Aeneas.Std.uncurry_apply_pair] at hd'
        cases Result.ok_injective hd'
        exact h3ok
      · rw [ite_eq_right hra]
        replace hrun := (evalWith_dite_neg hra).symm.trans hrun
        by_cases hrb : rb = true
        · rw [ite_eq_left hrb]
          replace hrun := (evalWith_dite_pos hrb).symm.trans hrun
          obtain ⟨⟨i1, self3, t3⟩, _, hmk, hrun⟩ := bind_body_ok hrun
          have hmk' := inductive.LevelCopy.mk_imax_src h2ok.1 h2ok.2 hq2 hmk
          have h3ok := levelCopy_mk_imax_wf h2ok hmk'
          rw [hmk', bind_ok]
          have hd := (MBody.evalWith_lift_ok hrun).1
          refine ⟨hd, ?_⟩
          simp only [Aeneas.Std.uncurry_apply_pair] at hd
          obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
          simp only [Aeneas.Std.uncurry_apply_pair] at hd'
          cases Result.ok_injective hd'
          exact h3ok
        · rw [ite_eq_right hrb]
          replace hrun := (evalWith_dite_neg hrb).symm.trans hrun
          have hd := (MBody.evalWith_lift_ok hrun).1
          refine ⟨hd, ?_⟩
          obtain ⟨⟨_, _⟩, _, hd'⟩ := bind_eq_ok hd
          simp only [Aeneas.Std.uncurry_apply_pair] at hd'
          cases Result.ok_injective hd'
          exact h2ok

private theorem levelCopy_level_wf :
    ∀ self t l out,
      inductive.LevelCopy.level self t l = ok out →
      LevelStoreOK t → LevelStoreOK out.2.2 := by
  partial_induct inductive.LevelCopy.level
  intro loop ih self t l out h hok
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some _ =>
    cases Result.ok_injective h
    exact hok
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, _, h⟩ := bind_eq_ok h
    cases u with
    | Zero =>
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases Result.ok_injective h
      exact hok
    | Param _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨o1, _⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases o1 with
      | none =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        exact hok
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        exact hok
    | Succ a =>
      obtain ⟨⟨⟨a1, rep⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      have h1ok : LevelStoreOK t1 := ih self t a ((a1, rep), self1, t1) h1 hok
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨⟨_, t2⟩, hlev, h⟩ := bind_eq_ok h
        have h2ok : LevelStoreOK t2 := terms_level_wf h1ok hlev
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        exact h2ok
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        exact h1ok
    | Max a b =>
      obtain ⟨⟨⟨a1, ra⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      have h1ok : LevelStoreOK t1 := ih self t a ((a1, ra), self1, t1) h1 hok
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨⟨b1, rb⟩, self2, t2⟩, h2, h⟩ := bind_eq_ok h
      have h2ok : LevelStoreOK t2 := ih self1 t1 b ((b1, rb), self2, t2) h2 h1ok
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
        have h3ok : LevelStoreOK t3 := levelCopy_mk_max_wf h2ok hmk
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        exact h3ok
      · split at h
        · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
          have h3ok : LevelStoreOK t3 := levelCopy_mk_max_wf h2ok hmk
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          cases Result.ok_injective h
          exact h3ok
        · obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          cases Result.ok_injective h
          exact h2ok
    | IMax a b =>
      obtain ⟨⟨⟨a1, ra⟩, self1, t1⟩, h1, h⟩ := bind_eq_ok h
      have h1ok : LevelStoreOK t1 := ih self t a ((a1, ra), self1, t1) h1 hok
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨⟨b1, rb⟩, self2, t2⟩, h2, h⟩ := bind_eq_ok h
      have h2ok : LevelStoreOK t2 := ih self1 t1 b ((b1, rb), self2, t2) h2 h1ok
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
        have h3ok : LevelStoreOK t3 := levelCopy_mk_imax_wf h2ok hmk
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        exact h3ok
      · split at h
        · obtain ⟨⟨_, _, t3⟩, hmk, h⟩ := bind_eq_ok h
          have h3ok : LevelStoreOK t3 := levelCopy_mk_imax_wf h2ok hmk
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          cases Result.ok_injective h
          exact h3ok
        · obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          cases Result.ok_injective h
          exact h2ok

/-- A legal twin run of `copy_levels::go_loop` (`inductive.rs:55-57`) gives the source equation, threading the
universe arena and interner invariants across each `LevelCopy::level` call. -/
theorem inductive.copy_levels.go_loop_src {iter : core.slice.iter.Iter U32}
    {t : term.Terms} {e : U32} {copy : inductive.LevelCopy}
    {cache : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {c : U32} {empty : Bool} {c1 : U32} {empty1 : Bool}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {out : alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : term.Terms × inductive.LevelCopy × alloc.vec.Vec U32}
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, (alloc.sync.Arc.deref t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.copy_levels.go_loop iter t e copy cache c empty c1 empty1 us out).eval
      (Twin.Body.Kernel.inductive.copy_levels.go_loop iter t e copy cache c empty c1 empty1 us out).entry q =
        .ok (r, rest)) :
    inductive.copy_levels.go_loop iter t e copy cache c empty c1 empty1 us out = .ok r := by
  rw [Twin.Body.Kernel.inductive.copy_levels.go_loop.eq_body] at run
  let spec : (u : Unit) →
      (core.slice.iter.Iter U32 × term.Terms × U32 × inductive.LevelCopy ×
        std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
        U32 × Bool × U32 × Bool × smallvec.SmallVec (Array U32 4#usize) U32 × alloc.vec.Vec U32) →
      Cursor pureSignature → (term.Terms × inductive.LevelCopy × alloc.vec.Vec U32) →
      Cursor pureSignature → Prop :=
    fun _ p q0 w0 _ =>
      LevelStoreOK p.2.1 → AllReplies (LegalReply pureClosures own) q0 →
      inductive.copy_levels.go_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2 = ok w0
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (iter, t, e, copy, cache, c, empty, c1, empty1, us, out) q r rest run ⟨levels, levelMap⟩ legal
  intro _ ⟨it, t0, e0, cp, ch, c0, em0, c10, em10, us0, out0⟩ callCore hcall q0 w0 mid0 hrun hok hq0
  dsimp only at hrun hok ⊢
  rw [inductive.copy_levels.go_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some l =>
    dsimp only
    obtain ⟨⟨⟨i, b⟩, cp1, t1⟩, mid1, hlev, hrun⟩ := bind_body_ok hrun
    have hlev' := inductive.LevelCopy.level_src hok.1 hok.2 hq0 hlev
    have h1ok : LevelStoreOK t1 := levelCopy_level_wf cp t0 l ((i, b), cp1, t1) hlev' hok
    obtain ⟨p1, hp1⟩ := body_prefix _ _ hlev
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq0)
    obtain ⟨out1, hout1, hrun⟩ := bind_lift_ok hrun
    rw [hlev', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hout1, bind_ok]
    exact hcall () (it1, t1, e0, cp1, ch, c0, em0, c10, em10, us0, out1) _ _ _
      (MBody.evalWith_call_ok hrun) h1ok hq1

end Leap.Host.Transfer
