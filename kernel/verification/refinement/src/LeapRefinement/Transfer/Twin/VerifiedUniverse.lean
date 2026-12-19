module

public import LeapRefinement.Host.Accessors

/-! Transfer lemmas for the `verified_universe` sources: a twin run on a cursor of legal replies is the source
equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `verified_universe.definitely_positive` walks the level tree under `id`, reading each node from the arena.

The spec of the recursive group carries, besides the source equation at the current cursor, the fact that a run
consumes a prefix — without the legality premise, so that the recursive call's prefix is available when the caller
must establish legality of the cursor the call returns at. -/
theorem verified_universe.definitely_positive_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {idv : U32}
    (hw : ArenaWF source) {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.definitely_positive source idv).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.definitely_positive source idv).entry q = ok (r, rest)) :
    Kernel.verified_universe.definitely_positive source idv = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_universe.definitely_positive.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF source → AllReplies (LegalReply pureClosures own) q →
        Kernel.verified_universe.definitely_positive source idv = ok r) := by
    refine Body.mutual_spec
      (spec := Function.const Unit fun (p : Kernel.verified_arena.Arena Kernel.level_ast.Univ × U32)
        (q : Cursor pureSignature) (w : Bool) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1 → AllReplies (LegalReply pureClosures own) q →
            Kernel.verified_universe.definitely_positive p.1 p.2 = ok w)) _ ?_ () (source, idv) q r rest h
    rintro ⟨⟩ ⟨src, i0⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hq'
    dsimp only at hw' hrun ⊢
    rw [Kernel.verified_universe.definitely_positive]
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    rw [hi, bind_ok]
    obtain ⟨o, mid1, hu, hrun⟩ := bind_body_ok hrun
    have hu' : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord src i = ok o :=
      arena_try_get_transfer .Univ hw'.base hq' hu
    obtain ⟨pre, hpre1⟩ := body_prefix _ _ hu
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
      rw [hpre1] at hq'; exact allReplies_suffix hq'
    cases o with
    | none => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
    | some node =>
      dsimp only at hrun ⊢
      cases node with
      | Zero => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
      | Param nm => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
      | Succ child =>
        dsimp only at hrun ⊢
        by_cases hc : child ≥ i0
        · simpa only [hi, hu', bind_ok, ite_eq_left hc] using (MBody.evalWith_lift_ok hrun).1
        · simpa only [hi, hu', bind_ok, ite_eq_right hc] using (MBody.evalWith_lift_ok hrun).1
      | Max a b =>
        dsimp only at hrun ⊢
        by_cases h1 : a ≥ i0
        · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
          simpa only [hi, hu', bind_ok, ite_eq_left h1] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
          by_cases h2 : b ≥ i0
          · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
            simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_left h2] using (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
            obtain ⟨left, mid2, hc1, hrun⟩ := bind_call_ok hrun
            have hcA : (∃ used, mid1 = used ++ mid2) ∧
                (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_universe.definitely_positive src a = ok left) :=
              hcall () (src, a) _ _ _ hc1
            obtain ⟨⟨u2, hu2⟩, hcA'⟩ := hcA
            have hleft' : Kernel.verified_universe.definitely_positive src a = ok left := hcA' hw' hq1
            have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
            by_cases hlt : left = true
            · rw [dite_eq_left hlt] at hrun
              obtain ⟨right, hright, hrun⟩ := bind_lift_ok hrun
              simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hleft', ite_eq_left hlt, hright]
                using (MBody.evalWith_lift_ok hrun).1
            · rw [dite_eq_right hlt] at hrun
              obtain ⟨right, mid3, hc2, hrun⟩ := bind_call_ok hrun
              have hcB : (∃ used, mid2 = used ++ mid3) ∧
                  (ArenaWF src → AllReplies (LegalReply pureClosures own) mid2 →
                    Kernel.verified_universe.definitely_positive src b = ok right) :=
                hcall () (src, b) _ _ _ hc2
              have hright' : Kernel.verified_universe.definitely_positive src b = ok right := hcB.2 hw' hq2
              simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hleft', ite_eq_right hlt, hright']
                using (MBody.evalWith_lift_ok hrun).1
      | IMax a b =>
        dsimp only at hrun ⊢
        by_cases h1 : a ≥ i0
        · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
          simpa only [hi, hu', bind_ok, ite_eq_left h1] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
          by_cases h2 : b ≥ i0
          · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
            simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_left h2] using (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
            have hc1 : callCore () (src, b) mid1 = ok (w', mid') := MBody.evalWith_call_ok hrun
            have hcC : (∃ used, mid1 = used ++ mid') ∧
                (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_universe.definitely_positive src b = ok w') :=
              hcall () (src, b) _ _ _ hc1
            simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2] using hcC.2 hw' hq1

  exact key.2 hw hq

/-- `verified_universe.normalize` normalizes the level `id` under `choices`, reading each node from the arena. -/
theorem verified_universe.normalize_flat_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {idv : U32} {choices : Slice (U32 × Bool)}
    (hw : FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record source.base) {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option (core.result.Result (alloc.vec.Vec (Option U32 × U32)) U32)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.normalize source idv choices).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.normalize source idv choices).entry q = ok (r, rest)) :
    Kernel.verified_universe.normalize source idv choices = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_universe.normalize.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record source.base → AllReplies (LegalReply pureClosures own) q →
        Kernel.verified_universe.normalize source idv choices = ok r) := by
    refine Body.mutual_spec
      (spec := Function.const Unit fun
        (p : Kernel.verified_arena.Arena Kernel.level_ast.Univ × U32 × Slice (U32 × Bool))
        (q : Cursor pureSignature)
        (w : Option (core.result.Result (alloc.vec.Vec (Option U32 × U32)) U32))
        (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record p.1.base → AllReplies (LegalReply pureClosures own) q →
            Kernel.verified_universe.normalize p.1 p.2.1 p.2.2 = ok w)) _ ?_ () (source, idv, choices) q r rest h
    rintro ⟨⟩ ⟨src, i0, ch⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hq'
    dsimp only at hw' hrun ⊢
    rw [Kernel.verified_universe.normalize]
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    rw [hi, bind_ok]
    obtain ⟨o, mid1, hu, hrun⟩ := bind_body_ok hrun
    have hu' : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord src i = ok o :=
      arena_try_get_transfer .Univ hw' hq' hu
    obtain ⟨pre, hpre1⟩ := body_prefix _ _ hu
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
      rw [hpre1] at hq'; exact allReplies_suffix hq'
    cases o with
    | none => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
    | some node =>
      dsimp only at hrun ⊢
      cases node with
      | Zero => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
      | Param nm => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
      | Succ child =>
        dsimp only at hrun ⊢
        by_cases hc : child ≥ i0
        · replace hrun := (evalWith_dite_pos hc).symm.trans hrun
          simpa only [hi, hu', bind_ok, ite_eq_left hc] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg hc).symm.trans hrun
          obtain ⟨x1, mid2, hc1, hrun⟩ := bind_call_ok hrun
          have hcA : (∃ used, mid1 = used ++ mid2) ∧
              (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid1 →
                Kernel.verified_universe.normalize src child ch = ok x1) :=
            hcall () (src, child, ch) _ _ _ hc1
          simpa only [hi, hu', bind_ok, ite_eq_right hc, (hcA.2 hw' hq1)]
            using (MBody.evalWith_lift_ok hrun).1
      | Max a b =>
        dsimp only at hrun ⊢
        by_cases h1 : a ≥ i0
        · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
          simpa only [hi, hu', bind_ok, ite_eq_left h1] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
          by_cases h2 : b ≥ i0
          · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
            simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_left h2] using (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
            obtain ⟨x1, mid2, hc1, hrun⟩ := bind_call_ok hrun
            have hcA : (∃ used, mid1 = used ++ mid2) ∧
                (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_universe.normalize src a ch = ok x1) :=
              hcall () (src, a, ch) _ _ _ hc1
            obtain ⟨⟨u2, hu2⟩, hcA'⟩ := hcA
            have hx1 : Kernel.verified_universe.normalize src a ch = ok x1 := hcA' hw' hq1
            have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
            cases x1 with
            | none =>
              simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hx1]
                using (MBody.evalWith_lift_ok hrun).1
            | some v1 =>
              dsimp only at hrun ⊢
              cases v1 with
              | Err e =>
                simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hx1]
                  using (MBody.evalWith_lift_ok hrun).1
              | Ok poly =>
                dsimp only at hrun ⊢
                obtain ⟨x2, mid3, hc2, hrun⟩ := bind_call_ok hrun
                have hcB : (∃ used, mid2 = used ++ mid3) ∧
                    (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid2 →
                      Kernel.verified_universe.normalize src b ch = ok x2) :=
                  hcall () (src, b, ch) _ _ _ hc2
                simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hx1, hcB.2 hw' hq2]
                  using (MBody.evalWith_lift_ok hrun).1
      | IMax a b =>
        dsimp only at hrun ⊢
        by_cases h1 : a ≥ i0
        · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
          simpa only [hi, hu', bind_ok, ite_eq_left h1] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
          by_cases h2 : b ≥ i0
          · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
            simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_left h2] using (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
            obtain ⟨x1, mid2, hc1, hrun⟩ := bind_call_ok hrun
            have hcA : (∃ used, mid1 = used ++ mid2) ∧
                (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_universe.normalize src b ch = ok x1) :=
              hcall () (src, b, ch) _ _ _ hc1
            obtain ⟨⟨u2, hu2⟩, hcA'⟩ := hcA
            have hx1 : Kernel.verified_universe.normalize src b ch = ok x1 := hcA' hw' hq1
            have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
            cases x1 with
            | none =>
              simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hx1]
                using (MBody.evalWith_lift_ok hrun).1
            | some v1 =>
              dsimp only at hrun ⊢
              cases v1 with
              | Err e =>
                simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hx1]
                  using (MBody.evalWith_lift_ok hrun).1
              | Ok poly =>
                dsimp only at hrun ⊢
                obtain ⟨c4, hc4, hrun⟩ := bind_lift_ok hrun
                cases c4 with
                | Zero =>
                  simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hx1, hc4]
                    using (MBody.evalWith_lift_ok hrun).1
                | Variable nm =>
                  simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hx1, hc4]
                    using (MBody.evalWith_lift_ok hrun).1
                | Positive =>
                  obtain ⟨x2, mid3, hc2, hrun⟩ := bind_call_ok hrun
                  have hcB : (∃ used, mid2 = used ++ mid3) ∧
                      (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid2 →
                        Kernel.verified_universe.normalize src a ch = ok x2) :=
                    hcall () (src, a, ch) _ _ _ hc2
                  simpa only [hi, hu', bind_ok, ite_eq_right h1, ite_eq_right h2, hx1, hc4, hcB.2 hw' hq2]
                    using (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hq

/-- `verified_universe.compare` normalizes both levels and compares their polynomials, retrying under one more
decision of the choice list when the comparison is undecided. -/
theorem verified_universe.compare_flat_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {av bv : U32}
    {choices : Slice (U32 × Bool)}
    (hw : FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record source.base) {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.compare source av bv choices).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.compare source av bv choices).entry q = ok (r, rest)) :
    Kernel.verified_universe.compare source av bv choices = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_universe.compare.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record source.base → AllReplies (LegalReply pureClosures own) q →
        Kernel.verified_universe.compare source av bv choices = ok r) := by
    refine Body.mutual_spec
      (spec := Function.const Unit fun
        (p : Kernel.verified_arena.Arena Kernel.level_ast.Univ × U32 × U32 × Slice (U32 × Bool))
        (q : Cursor pureSignature) (w : Bool) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record p.1.base → AllReplies (LegalReply pureClosures own) q →
            Kernel.verified_universe.compare p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _ ?_
      () (source, av, bv, choices) q r rest h
    rintro ⟨⟩ ⟨src, ia, ib, ch⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hq'
    dsimp only at hw' hrun ⊢
    rw [Kernel.verified_universe.compare]
    by_cases heq : ia = ib
    · replace hrun := (evalWith_dite_pos heq).symm.trans hrun
      simpa only [ite_eq_left heq, bind_ok] using (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg heq).symm.trans hrun
      obtain ⟨x, mid2, hx, hrun⟩ := bind_body_ok hrun
      have hx' : Kernel.verified_universe.normalize src ia ch = ok x :=
        verified_universe.normalize_flat_src hw' hq' hx
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hx
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := by
        rw [hpre1] at hq'; exact allReplies_suffix hq'
      cases x with
      | none =>
        simpa only [ite_eq_right heq, bind_ok, hx'] using (MBody.evalWith_lift_ok hrun).1
      | some v1 =>
        dsimp only at hrun ⊢
        obtain ⟨y, mid3, hy, hrun⟩ := bind_body_ok hrun
        have hy' : Kernel.verified_universe.normalize src ib ch = ok y :=
          verified_universe.normalize_flat_src hw' hq2 hy
        obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hy
        have hq3 : AllReplies (LegalReply pureClosures own) mid3 := by
          rw [hpre2] at hq2; exact allReplies_suffix hq2
        cases y with
        | none =>
          simpa only [ite_eq_right heq, bind_ok, hx', hy'] using (MBody.evalWith_lift_ok hrun).1
        | some v2 =>
          dsimp only at hrun ⊢
          obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
          cases v1 with
          | Err nm =>
            cases Result.ok_injective hs
            obtain ⟨o2, ho2, hrun⟩ := bind_lift_ok hrun
            cases o2 with
            | none =>
              simpa only [ite_eq_right heq, bind_ok, hx', hy', ho2]
                using (MBody.evalWith_lift_ok hrun).1
            | some c =>
              dsimp only at hrun ⊢
              obtain ⟨b1, mid4, hc1, hrun⟩ := bind_call_ok hrun
              have hcA : (∃ used, mid3 = used ++ mid4) ∧
                  (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid3 →
                    Kernel.verified_universe.compare src ia ib c.deref = ok b1) :=
                hcall () (src, ia, ib, c.deref) _ _ _ hc1
              obtain ⟨⟨u4, hu4⟩, hcA'⟩ := hcA
              have hb1 : Kernel.verified_universe.compare src ia ib c.deref = ok b1 := hcA' hw' hq3
              have hq4 : AllReplies (LegalReply pureClosures own) mid4 := allReplies_suffix (hu4 ▸ hq3)
              by_cases hbt : b1 = true
              · replace hrun := (evalWith_dite_pos hbt).symm.trans hrun
                obtain ⟨o3, ho3, hrun⟩ := bind_lift_ok hrun
                cases o3 with
                | none =>
                  simpa only [ite_eq_right heq, bind_ok, hx', hy', ho2, hb1, ite_eq_left hbt, ho3]
                    using (MBody.evalWith_lift_ok hrun).1
                | some c1 =>
                  dsimp only at hrun ⊢
                  have hc1' : callCore () (src, ia, ib, c1.deref) mid4 = ok (w', mid') :=
                    MBody.evalWith_call_ok hrun
                  have hcB : (∃ used, mid4 = used ++ mid') ∧
                      (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid4 →
                        Kernel.verified_universe.compare src ia ib c1.deref = ok w') :=
                    hcall () (src, ia, ib, c1.deref) _ _ _ hc1'
                  simpa only [ite_eq_right heq, bind_ok, hx', hy', ho2, hb1, ite_eq_left hbt, ho3]
                    using hcB.2 hw' hq4
              · replace hrun := (evalWith_dite_neg hbt).symm.trans hrun
                simpa only [ite_eq_right heq, bind_ok, hx', hy', ho2, hb1, ite_eq_right hbt]
                  using (MBody.evalWith_lift_ok hrun).1
          | Ok left =>
            cases v2 with
            | Err nm =>
              cases Result.ok_injective hs
              obtain ⟨o2, ho2, hrun⟩ := bind_lift_ok hrun
              cases o2 with
              | none =>
                simpa only [ite_eq_right heq, bind_ok, hx', hy', ho2]
                  using (MBody.evalWith_lift_ok hrun).1
              | some c =>
                dsimp only at hrun ⊢
                obtain ⟨b1, mid4, hc1, hrun⟩ := bind_call_ok hrun
                have hcA : (∃ used, mid3 = used ++ mid4) ∧
                    (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid3 →
                      Kernel.verified_universe.compare src ia ib c.deref = ok b1) :=
                  hcall () (src, ia, ib, c.deref) _ _ _ hc1
                obtain ⟨⟨u4, hu4⟩, hcA'⟩ := hcA
                have hb1 : Kernel.verified_universe.compare src ia ib c.deref = ok b1 := hcA' hw' hq3
                have hq4 : AllReplies (LegalReply pureClosures own) mid4 := allReplies_suffix (hu4 ▸ hq3)
                by_cases hbt : b1 = true
                · replace hrun := (evalWith_dite_pos hbt).symm.trans hrun
                  obtain ⟨o3, ho3, hrun⟩ := bind_lift_ok hrun
                  cases o3 with
                  | none =>
                    simpa only [ite_eq_right heq, bind_ok, hx', hy', ho2, hb1, ite_eq_left hbt, ho3]
                      using (MBody.evalWith_lift_ok hrun).1
                  | some c1 =>
                    dsimp only at hrun ⊢
                    have hc1' : callCore () (src, ia, ib, c1.deref) mid4 = ok (w', mid') :=
                      MBody.evalWith_call_ok hrun
                    have hcB : (∃ used, mid4 = used ++ mid') ∧
                        (FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record src.base → AllReplies (LegalReply pureClosures own) mid4 →
                          Kernel.verified_universe.compare src ia ib c1.deref = ok w') :=
                      hcall () (src, ia, ib, c1.deref) _ _ _ hc1'
                    simpa only [ite_eq_right heq, bind_ok, hx', hy', ho2, hb1, ite_eq_left hbt, ho3]
                      using hcB.2 hw' hq4
                · replace hrun := (evalWith_dite_neg hbt).symm.trans hrun
                  simpa only [ite_eq_right heq, bind_ok, hx', hy', ho2, hb1, ite_eq_right hbt]
                    using (MBody.evalWith_lift_ok hrun).1
            | Ok right =>
              obtain ⟨result, hres, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              dsimp only at hrun ⊢
              simpa only [ite_eq_right heq, bind_ok, hx', hy', hres] using (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hq

/-- `verified_universe.less_or_equal` is `compare` under the empty choice list. -/
theorem verified_universe.less_or_equal_flat_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {av bv : U32} (hw : FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record source.base)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.less_or_equal source av bv).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.less_or_equal source av bv).entry q = ok (r, rest)) :
    Kernel.verified_universe.less_or_equal source av bv = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_universe.less_or_equal.eq_body] at h
  exact verified_universe.compare_flat_src
    (choices := (alloc.vec.Vec.new (U32 × Bool)).deref) hw hq h

/-- `verified_universe.equivalent` compares both ways: the first comparison picks whether the second runs. -/
theorem verified_universe.equivalent_flat_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {av bv : U32} (hw : FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record source.base)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.equivalent source av bv).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.equivalent source av bv).entry q = ok (r, rest)) :
    Kernel.verified_universe.equivalent source av bv = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_universe.equivalent.eq_body] at h
  unfold Kernel.verified_universe.equivalent
  obtain ⟨a1, mid1, hc1, h⟩ := body_bind_ok h
  have hc1' : Kernel.verified_universe.less_or_equal source av bv = ok a1 :=
    verified_universe.less_or_equal_flat_src hw hq hc1
  rw [hc1', bind_ok]
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hc1
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
    rw [hpre] at hq; exact allReplies_suffix hq
  by_cases hb : a1 = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    exact verified_universe.less_or_equal_flat_src hw hq1 h
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb, ↓reduceIte, Bool.false_eq_true]
    exact (body_lift_ok h).1

theorem nbe.Engine.level_eq_flat_src {self : nbe.Engine} {a b : U32}
    (wf : FlatBaseOK Leap.Host.Generated.PageRecordKind.Univ.record self.s.u.levels.base)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq self a b).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq self a b).entry q = ok (r, rest)) :
    nbe.Engine.level_eq self a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq.eq_body] at h
  unfold nbe.Engine.level_eq
  by_cases same : a = b
  · rw [ite_eq_left same]
    exact (body_lift_ok ((body_dite_pos same).symm.trans h)).1
  · rw [ite_eq_right same]
    replace h := (body_dite_neg same).symm.trans h
    obtain ⟨low, lowEq, h⟩ := body_bind_lift_ok h
    obtain ⟨high, highEq, h⟩ := body_bind_lift_ok h
    obtain ⟨hit, hitEq, h⟩ := body_bind_lift_ok h
    rw [lowEq, bind_ok, highEq, bind_ok, hitEq, bind_ok]
    cases hit with
    | some => exact (body_lift_ok h).1
    | none =>
      obtain ⟨value, middle, compareRun, tailRun⟩ := body_bind_ok h
      have compareEq : term.Universes.level_eq self.s.u a b = ok value :=
        verified_universe.equivalent_flat_src wf hq compareRun
      rw [compareEq, bind_ok]
      exact (body_lift_ok tailRun).1

theorem verified_universe.normalize_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {idv : U32} {choices : Slice (U32 × Bool)}
    (hw : ArenaWF source) {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option (core.result.Result (alloc.vec.Vec (Option U32 × U32)) U32)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.normalize source idv choices).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.normalize source idv choices).entry q = ok (r, rest)) :
    Kernel.verified_universe.normalize source idv choices = ok r :=
  verified_universe.normalize_flat_src hw.base hq h

theorem verified_universe.compare_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {av bv : U32}
    {choices : Slice (U32 × Bool)}
    (hw : ArenaWF source) {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.compare source av bv choices).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.compare source av bv choices).entry q = ok (r, rest)) :
    Kernel.verified_universe.compare source av bv choices = ok r :=
  verified_universe.compare_flat_src hw.base hq h

theorem verified_universe.less_or_equal_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {av bv : U32} (hw : ArenaWF source)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.less_or_equal source av bv).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.less_or_equal source av bv).entry q = ok (r, rest)) :
    Kernel.verified_universe.less_or_equal source av bv = ok r :=
  verified_universe.less_or_equal_flat_src hw.base hq h

theorem verified_universe.equivalent_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {av bv : U32} (hw : ArenaWF source)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.equivalent source av bv).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.equivalent source av bv).entry q = ok (r, rest)) :
    Kernel.verified_universe.equivalent source av bv = ok r :=
  verified_universe.equivalent_flat_src hw.base hq h

end Leap.Host.Transfer
