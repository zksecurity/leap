module

public import LeapRefinement.Transfer.Twin.ParseViews
public import LeapRefinement.Transfer.Twin.ScopeBackend

/-! Transfer lemmas for the `parse.views` loops: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `parse.views.ModuleViews.push_ready_loop` sifts a newly appended module up the ready heap, swapping it with each
parent it precedes. -/
theorem parse.views.ModuleViews.push_ready_loop_src
    {self : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {module i : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize × Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop self ready module i).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop self ready module i).entry q =
        ok (r, rest)) :
    parse.views.ModuleViews.push_ready_loop self ready module i = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK GetKind.ArcStr.kind.record self.names →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.push_ready_loop self ready module i = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : parse.views.ModuleViews × alloc.vec.Vec Usize × Usize × Usize)
        (q : Cursor pureSignature) (w : alloc.vec.Vec Usize × Usize) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (FlatBaseOK GetKind.ArcStr.kind.record p.1.names →
            AllReplies (LegalReply pureClosures own) q →
            parse.views.ModuleViews.push_ready_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
      ?_ () (self, ready, module, i) q r rest h
    intro _ ⟨mv, rd, md, iv⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hb' hq'
    dsimp only at hb' hrun ⊢
    rw [parse.views.ModuleViews.push_ready_loop]
    obtain ⟨sv0, mid1, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
    by_cases hc : (iv != 0#usize) = true
    · rw [dite_eq_left hc] at hbr
      obtain ⟨t1, ht1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨par, hpar, hbr⟩ := bind_lift_ok hbr
      obtain ⟨pr, hpr, hbr⟩ := bind_lift_ok hbr
      obtain ⟨b1, midB, hnb, hbr⟩ := bind_body_ok hbr
      have hnb' : parse.views.ModuleViews.name_precedes mv md pr = ok b1 :=
        parse.views.ModuleViews.name_precedes_src hb' hq' hnb
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hnb
      have hqB : AllReplies (LegalReply pureClosures own) midB := by
        rw [hpre1] at hq'; exact allReplies_suffix hq'
      obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok hbr
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid ▸ hqB
      by_cases hb1 : b1 = true
      · rw [ite_eq_left hb1] at hv
        obtain ⟨i6, hi6, hv⟩ := bind_eq_ok hv
        obtain ⟨_, bk⟩ := i6
        have hsv : sv0 = Sum.inr (mv, bk pr, md, par) := (Result.ok_injective hv).symm
        subst sv0
        dsimp only at hrun ⊢
        have hcall1 : callCore () (mv, bk pr, md, par) mid1 = ok (w0, mid0) :=
          MBody.evalWith_call_ok hrun
        simp only [bind_ok, ite_eq_left hc, ht1, hpar, hpr, hnb', ite_eq_left hb1,
          hi6] at ⊢
        change Std.bind (ok (Sum.inr (mv, bk pr, md, par))) _ = ok w0
        rw [bind_ok]
        change mv.push_ready_loop (bk pr) md par = ok w0
        exact (hcall () _ _ _ _ hcall1).2 hb' hq1
      · rw [ite_eq_right hb1] at hv
        have hsv : sv0 = Sum.inl () := (Result.ok_injective hv).symm
        subst sv0
        dsimp only at hrun ⊢
        simp only [bind_ok, ite_eq_left hc, ht1, hpar, hpr, hnb', ite_eq_right hb1]
          at ⊢
        exact (MBody.evalWith_lift_ok hrun).1
    · rw [dite_eq_right hc] at hbr
      obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok hbr
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid ▸ hq'
      have hsv : sv0 = Sum.inl () := (Result.ok_injective hv).symm
      subst sv0
      dsimp only at hrun ⊢
      simp only [bind_ok, ite_eq_right hc] at ⊢
      exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hb hq

/-- `parse.views.ModuleViews.push_ready` appends a module to the ready heap and sifts it up. -/
theorem parse.views.ModuleViews.push_ready_src
    {self : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {module : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready self ready module).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready self ready module).entry q = ok (r, rest)) :
    parse.views.ModuleViews.push_ready self ready module = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.push_ready.eq_body] at h
  unfold parse.views.ModuleViews.push_ready
  obtain ⟨rd1, hrd1, h⟩ := body_bind_lift_ok h
  rw [hrd1, bind_ok]
  obtain ⟨lp, mid, hloop, h⟩ := body_bind_ok h
  have hloop' : parse.views.ModuleViews.push_ready_loop self rd1 module ready.len = ok lp :=
    parse.views.ModuleViews.push_ready_loop_src hb hq hloop
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hloop
  have hq1 : AllReplies (LegalReply pureClosures own) mid := by
    rw [hpre] at hq; exact allReplies_suffix hq
  rw [hloop', bind_ok]
  exact (body_lift_ok h).1

/-- `parse.views.ModuleViews.release_dependents_loop` decrements each dependent's indegree and pushes those that reach
zero onto the ready heap. -/
theorem parse.views.ModuleViews.release_dependents_loop_src
    {dependents : Slice Usize} {self : parse.views.ModuleViews} {indegree : Slice Usize}
    {ready : alloc.vec.Vec Usize} {i : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Slice Usize × alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.release_dependents_loop
        dependents self indegree ready i).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.release_dependents_loop
        dependents self indegree ready i).entry q = ok (r, rest)) :
    parse.views.ModuleViews.release_dependents_loop dependents self indegree ready i = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.release_dependents_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK GetKind.ArcStr.kind.record self.names →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.release_dependents_loop dependents self indegree ready i = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : Slice Usize × parse.views.ModuleViews × Slice Usize × alloc.vec.Vec Usize × Usize)
        (q : Cursor pureSignature) (w : Slice Usize × alloc.vec.Vec Usize) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (FlatBaseOK GetKind.ArcStr.kind.record p.2.1.names →
            AllReplies (LegalReply pureClosures own) q →
            parse.views.ModuleViews.release_dependents_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
              ok w)) _
      ?_ () (dependents, self, indegree, ready, i) q r rest h
    intro _ ⟨dp, mv, ig, rd, iv⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hb' hq'
    dsimp only at hb' hrun ⊢
    rw [parse.views.ModuleViews.release_dependents_loop]
    by_cases hc : iv < dp.len
    · rw [dite_eq_left hc] at hrun
      obtain ⟨a1, h1, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a2, h2, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a3, h3, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a4, h4, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a5, h5, hrun⟩ := bind_lift_ok hrun
      obtain ⟨bp, midB, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
      by_cases hz : a5 = 0#usize
      · rw [dite_eq_left hz] at hbr
        have hpush : (Twin.Body.Kernel.parse.views.ModuleViews.push_ready mv rd a1).eval
            (Twin.Body.Kernel.parse.views.ModuleViews.push_ready mv rd a1).entry q0 = ok (bp, midB) :=
          MBody.evalWith_ofBody_ok hbr
        have hpush' : parse.views.ModuleViews.push_ready mv rd a1 = ok bp :=
          parse.views.ModuleViews.push_ready_src hb' hq' hpush
        obtain ⟨pre, hpre⟩ := body_prefix _ _ hpush
        have hqP : AllReplies (LegalReply pureClosures own) midB := by
          rw [hpre] at hq'; exact allReplies_suffix hq'
        obtain ⟨a6, h6, hrun⟩ := bind_lift_ok hrun
        have hcall1 : callCore () (dp, mv, a4, bp, a6) midB = ok (w0, mid0) :=
          MBody.evalWith_call_ok hrun
        simp only [bind_ok, ite_eq_left hc, h1, h2, h3, h4, h5, ite_eq_left hz,
          hpush', h6] at ⊢
        change parse.views.ModuleViews.release_dependents_loop dp mv a4 bp a6 = ok w0
        exact (hcall () _ _ _ _ hcall1).2 hb' hqP
      · rw [dite_eq_right hz] at hbr
        obtain ⟨hbrv, hmidb⟩ := MBody.evalWith_lift_ok hbr
        have hbd : bp = rd := (Result.ok_injective hbrv).symm
        obtain ⟨a6, h6, hrun⟩ := bind_lift_ok hrun
        rw [hbd] at hrun
        have hqB : AllReplies (LegalReply pureClosures own) midB := hmidb ▸ hq'
        have hcall1 : callCore () (dp, mv, a4, rd, a6) midB = ok (w0, mid0) :=
          MBody.evalWith_call_ok hrun
        simp only [bind_ok, ite_eq_left hc, h1, h2, h3, h4, h5, ite_eq_right hz,
          h6] at ⊢
        change parse.views.ModuleViews.release_dependents_loop dp mv a4 rd a6 = ok w0
        exact (hcall () _ _ _ _ hcall1).2 hb' hqB
    · rw [dite_eq_right hc] at hrun
      simp only [ite_eq_right hc] at ⊢
      exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hb hq

/-- `parse.views.ModuleViews.release_dependents` walks the dependent list from zero. -/
theorem parse.views.ModuleViews.release_dependents_src
    {self : parse.views.ModuleViews} {dependents indegree : Slice Usize} {ready : alloc.vec.Vec Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Slice Usize × alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.release_dependents self dependents indegree ready).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.release_dependents self dependents indegree ready).entry q =
        ok (r, rest)) :
    parse.views.ModuleViews.release_dependents self dependents indegree ready = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.release_dependents.eq_body] at h
  exact parse.views.ModuleViews.release_dependents_loop_src hb hq h

/-- `parse.views.ModuleViews.pop_ready_loop` sifts the ready heap, taking the smaller child by `name_precedes`. -/
theorem parse.views.ModuleViews.pop_ready_loop_src
    {self : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize} {first last i : Usize} {s : Str}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize × Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop self ready first last i s).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop self ready first last i s).entry q =
        ok (r, rest)) :
    parse.views.ModuleViews.pop_ready_loop self ready first last i s = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK GetKind.ArcStr.kind.record self.names →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.pop_ready_loop self ready first last i s = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : parse.views.ModuleViews × alloc.vec.Vec Usize × Usize × Usize × Usize × Str)
        (q : Cursor pureSignature) (w : alloc.vec.Vec Usize × Usize) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (FlatBaseOK GetKind.ArcStr.kind.record p.1.names →
            AllReplies (LegalReply pureClosures own) q →
            parse.views.ModuleViews.pop_ready_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
              ok w)) _
      ?_ () (self, ready, first, last, i, s) q r rest h
    intro _ ⟨mv, rd, f0, ls, iv, sv⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hb' hq'
    dsimp only at hb' hrun ⊢
    rw [parse.views.ModuleViews.pop_ready_loop]
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    rw [hi2, bind_ok]
    dsimp only at hrun ⊢
    obtain ⟨sv0, mid1, hbr, hrun⟩ := MBody.evalWith_bind_ok hrun
    by_cases hc : iv < i2
    · rw [dite_eq_left hc] at hbr
      obtain ⟨t1, ht1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨ch1, hch1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨ri1, hri1, hbr⟩ := bind_lift_ok hbr
      obtain ⟨c1, midA, hbrA, hbr⟩ := MBody.evalWith_bind_ok hbr
      by_cases hc2 : ri1 < rd.len
      · rw [dite_eq_left hc2] at hbrA
        obtain ⟨vr, hvr, hbrA⟩ := bind_lift_ok hbrA
        obtain ⟨vc, hvc, hbrA⟩ := bind_lift_ok hbrA
        obtain ⟨b1, midB, hnb1, hbrA⟩ := bind_body_ok hbrA
        have hnb1' : parse.views.ModuleViews.name_precedes mv vr vc = ok b1 :=
          parse.views.ModuleViews.name_precedes_src hb' hq' hnb1
        obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hnb1
        have hqB : AllReplies (LegalReply pureClosures own) midB := by
          rw [hpre1] at hq'; exact allReplies_suffix hq'
        obtain ⟨hv1c, hmid1c⟩ := MBody.evalWith_lift_ok hbrA
        have hqA : AllReplies (LegalReply pureClosures own) midA := hmid1c ▸ hqB
        by_cases hb1 : b1 = true
        · rw [ite_eq_left hb1] at hv1c
          have hc1 : c1 = ri1 := (Result.ok_injective hv1c).symm
          subst c1
          obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
          obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
          have hnb2' : parse.views.ModuleViews.name_precedes mv v1 ls = ok b2 :=
            parse.views.ModuleViews.name_precedes_src hb' hqA hnb2
          obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hnb2
          have hqC : AllReplies (LegalReply pureClosures own) midC := by
            rw [hpre2] at hqA; exact allReplies_suffix hqA
          have hvv : v1 = vr := by rw [hvr] at hv1; exact (Result.ok_injective hv1).symm
          rw [hvv] at hnb2'
          obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
          have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
          by_cases hb2 : b2 = true
          · rw [ite_eq_left hb2] at hv2
            obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
            obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
            have hi6v : i6 = vr := by rw [hvr] at hi6; exact (Result.ok_injective hi6).symm
            have hsv : sv0 = Sum.inr (mv, bk i6, f0, ls, ri1, sv) := (Result.ok_injective hv2).symm
            subst sv0
            dsimp only at hrun ⊢
            have hcall1 : callCore () (mv, bk i6, f0, ls, ri1, sv) mid1 = ok (w0, mid0) :=
              MBody.evalWith_call_ok hrun
            simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_left hc2, hvr,
              hvc, hnb1', ite_eq_left hb1, hnb2', ite_eq_left hb2] at ⊢
            simp only [bind_ok, hbk] at ⊢
            rw [← hi6v] at ⊢
            change Std.bind (ok (Sum.inr (mv, bk i6, f0, ls, ri1, sv))) _ = ok w0
            rw [bind_ok]
            change mv.pop_ready_loop (bk i6) f0 ls ri1 sv = ok w0
            exact (hcall () _ _ _ _ hcall1).2 hb' hq1
          · rw [ite_eq_right hb2] at hv2
            have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
            subst sv0
            dsimp only at hrun ⊢
            simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_left hc2, hvr,
              hvc, hnb1', ite_eq_left hb1, hnb2', ite_eq_right hb2] at ⊢
            exact (MBody.evalWith_lift_ok hrun).1
        · rw [ite_eq_right hb1] at hv1c
          have hc1 : c1 = ch1 := (Result.ok_injective hv1c).symm
          subst c1
          obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
          obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
          have hnb2' : parse.views.ModuleViews.name_precedes mv v1 ls = ok b2 :=
            parse.views.ModuleViews.name_precedes_src hb' hqA hnb2
          have hvv : v1 = vc := by rw [hvc] at hv1; exact (Result.ok_injective hv1).symm
          rw [hvv] at hnb2'
          obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hnb2
          have hqC : AllReplies (LegalReply pureClosures own) midC := by
            rw [hpre2] at hqA; exact allReplies_suffix hqA
          obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
          have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
          by_cases hb2 : b2 = true
          · rw [ite_eq_left hb2] at hv2
            obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
            obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
            have hiv : i6 = vc := by rw [hi6] at hvc; exact Result.ok_injective hvc
            rw [hiv] at hv2
            have hsv : sv0 = Sum.inr (mv, bk vc, f0, ls, ch1, sv) := (Result.ok_injective hv2).symm
            subst sv0
            dsimp only at hrun ⊢
            have hcall1 : callCore () (mv, bk vc, f0, ls, ch1, sv) mid1 = ok (w0, mid0) :=
              MBody.evalWith_call_ok hrun
            simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_left hc2, hvr,
              hvc, hnb1', ite_eq_right hb1, hnb2', ite_eq_left hb2] at ⊢
            simp only [bind_ok, hbk] at ⊢
            change Std.bind (ok (Sum.inr (mv, bk vc, f0, ls, ch1, sv))) _ = ok w0
            rw [bind_ok]
            change mv.pop_ready_loop (bk vc) f0 ls ch1 sv = ok w0
            exact (hcall () _ _ _ _ hcall1).2 hb' hq1
          · rw [ite_eq_right hb2] at hv2
            have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
            subst sv0
            dsimp only at hrun ⊢
            simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_left hc2, hvr,
              hvc, hnb1', ite_eq_right hb1, hnb2', ite_eq_right hb2] at ⊢
            exact (MBody.evalWith_lift_ok hrun).1
      · rw [dite_eq_right hc2] at hbrA
        obtain ⟨hv1c, hmid1c⟩ := MBody.evalWith_lift_ok hbrA
        have hqA : AllReplies (LegalReply pureClosures own) midA := hmid1c ▸ hq'
        have hc1 : c1 = ch1 := (Result.ok_injective hv1c).symm
        subst c1
        obtain ⟨v1, hv1, hbr⟩ := bind_lift_ok hbr
        obtain ⟨b2, midC, hnb2, hbr⟩ := bind_body_ok hbr
        have hnb2' : parse.views.ModuleViews.name_precedes mv v1 ls = ok b2 :=
          parse.views.ModuleViews.name_precedes_src hb' hqA hnb2
        obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hnb2
        have hqC : AllReplies (LegalReply pureClosures own) midC := by
          rw [hpre2] at hqA; exact allReplies_suffix hqA
        obtain ⟨hv2, hmid2⟩ := MBody.evalWith_lift_ok hbr
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid2 ▸ hqC
        by_cases hb2 : b2 = true
        · rw [ite_eq_left hb2] at hv2
          obtain ⟨i6, hi6, hv2⟩ := bind_eq_ok hv2
          obtain ⟨⟨_, bk⟩, hbk, hv2⟩ := bind_eq_ok hv2
          have hiv : i6 = v1 := by rw [hi6] at hv1; exact Result.ok_injective hv1
          rw [hiv] at hv2
          have hsv : sv0 = Sum.inr (mv, bk v1, f0, ls, ch1, sv) := (Result.ok_injective hv2).symm
          subst sv0
          dsimp only at hrun ⊢
          have hcall1 : callCore () (mv, bk v1, f0, ls, ch1, sv) mid1 = ok (w0, mid0) :=
            MBody.evalWith_call_ok hrun
          simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_right hc2,
            hv1, hnb2', ite_eq_left hb2] at ⊢
          simp only [bind_ok, hbk] at ⊢
          change Std.bind (ok (Sum.inr (mv, bk v1, f0, ls, ch1, sv))) _ = ok w0
          rw [bind_ok]
          change mv.pop_ready_loop (bk v1) f0 ls ch1 sv = ok w0
          exact (hcall () _ _ _ _ hcall1).2 hb' hq1
        · rw [ite_eq_right hb2] at hv2
          have hsv : sv0 = Sum.inl () := (Result.ok_injective hv2).symm
          subst sv0
          dsimp only at hrun ⊢
          simp only [bind_ok, ite_eq_left hc, ht1, hch1, hri1, ite_eq_right hc2,
            hv1, hnb2', ite_eq_right hb2] at ⊢
          exact (MBody.evalWith_lift_ok hrun).1
    · rw [dite_eq_right hc] at hbr
      obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok hbr
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hmid ▸ hq'
      have hsv : sv0 = Sum.inl () := (Result.ok_injective hv).symm
      subst sv0
      dsimp only at hrun ⊢
      simp only [bind_ok, ite_eq_right hc] at ⊢
      exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hb hq

/-- `parse.views.ModuleViews.pop_ready` pops the heap root, sifts the last element down, and returns the root. -/
theorem parse.views.ModuleViews.pop_ready_src
    {self : parse.views.ModuleViews} {ready : alloc.vec.Vec Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option Usize × alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready self ready).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready self ready).entry q = ok (r, rest)) :
    parse.views.ModuleViews.pop_ready self ready = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.pop_ready.eq_body] at h
  unfold parse.views.ModuleViews.pop_ready
  obtain ⟨e1, he1, h⟩ := body_bind_lift_ok h
  rw [he1, bind_ok]
  by_cases hc : e1 = true
  · replace h := (body_dite_pos hc).symm.trans h
    simp only [hc, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hc).symm.trans h
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨f1, hf1, h⟩ := body_bind_lift_ok h
    rw [hf1, bind_ok]
    obtain ⟨pp, hpp, h⟩ := body_bind_lift_ok h
    rw [hpp, bind_ok]
    obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
    change Std.bind (core.option.Option.expect pp.1 (toStr "the ready heap is nonempty")) _ = Result.ok r
    rw [hm1]
    rw [bind_ok]
    obtain ⟨e2, he2, h⟩ := body_bind_lift_ok h
    rw [he2, bind_ok]
    by_cases hc2 : e2 = true
    · replace h := (body_dite_pos hc2).symm.trans h
      simp only [hc2, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hc2).symm.trans h
      simp only [hc2, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨lp, mid, hloop, h⟩ := body_bind_ok h
      have hloop' : parse.views.ModuleViews.pop_ready_loop self pp.2 f1 m1 0#usize
          (toStr "the ready heap is nonempty") = ok lp :=
        parse.views.ModuleViews.pop_ready_loop_src hb hq hloop
      obtain ⟨pre, hpre⟩ := body_prefix _ _ hloop
      have hq1 : AllReplies (LegalReply pureClosures own) mid := by
        rw [hpre] at hq; exact allReplies_suffix hq
      rw [hloop', bind_ok]
      exact (body_lift_ok h).1

/-- `parse.views.ModuleViews.canonical_ranks_loop1` pops ranks off the heap until it is empty. -/
theorem parse.views.ModuleViews.canonical_ranks_loop1_src
    {ready : alloc.vec.Vec Usize} {mv : parse.views.ModuleViews} {indegree : alloc.vec.Vec Usize}
    {dependents : alloc.vec.Vec (alloc.vec.Vec Usize)} {ranks : alloc.vec.Vec Usize} {rank : Usize}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record mv.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec Usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop1
        ready mv indegree dependents ranks rank).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop1
        ready mv indegree dependents ranks rank).entry q = ok (r, rest)) :
    parse.views.ModuleViews.canonical_ranks_loop1 ready mv indegree dependents ranks rank = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop1.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK GetKind.ArcStr.kind.record mv.names →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.canonical_ranks_loop1 ready mv indegree dependents ranks rank = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : alloc.vec.Vec Usize × parse.views.ModuleViews × alloc.vec.Vec Usize ×
          alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize × Usize)
        (q : Cursor pureSignature) (w : alloc.vec.Vec Usize) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (FlatBaseOK GetKind.ArcStr.kind.record p.2.1.names →
            AllReplies (LegalReply pureClosures own) q →
            parse.views.ModuleViews.canonical_ranks_loop1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
              p.2.2.2.2.2 = ok w)) _
      ?_ () (ready, mv, indegree, dependents, ranks, rank) q r rest h
    intro _ ⟨rd, mvv, ig, dp, rk, rn⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hb' hq'
    dsimp only at hb' hrun ⊢
    rw [parse.views.ModuleViews.canonical_ranks_loop1]
    obtain ⟨pr, midP, hpop, hrun⟩ := bind_body_ok hrun
    have hpop' : parse.views.ModuleViews.pop_ready mvv rd = ok pr :=
      parse.views.ModuleViews.pop_ready_src hb' hq' hpop
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hpop
    have hqP : AllReplies (LegalReply pureClosures own) midP := by
      rw [hpre] at hq'; exact allReplies_suffix hq'
    obtain ⟨ao, ar⟩ := pr
    change Std.bind (parse.views.ModuleViews.pop_ready mvv rd) _ = Result.ok w0
    rw [hpop']
    rw [bind_ok]
    cases ao with
    | none =>
      change Result.ok rk = Result.ok w0
      exact (MBody.evalWith_lift_ok hrun).1
    | some val =>
      obtain ⟨a1, hm1, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a2, h2, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a3, h3, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a4, h4, hrun⟩ := bind_lift_ok hrun
      obtain ⟨bd, midB, hrel, hrun⟩ := bind_body_ok hrun
      have hrel' : parse.views.ModuleViews.release_dependents mvv a3.deref a4.1 ar = ok bd :=
        parse.views.ModuleViews.release_dependents_src hb' hqP hrel
      obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hrel
      have hqB : AllReplies (LegalReply pureClosures own) midB := by
        rw [hpre2] at hqP; exact allReplies_suffix hqP
      have hcall1 : callCore () (bd.2, mvv, a4.2 bd.1, dp, a1.2 rn, a2) midB = ok (w0, mid0) :=
        MBody.evalWith_call_ok hrun
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) rk val) _ = Result.ok w0
      rw [hm1]
      rw [bind_ok]
      dsimp only
      change Std.bind (lift (rn.wrapping_add 1#usize)) _ = Result.ok w0
      rw [h2]
      rw [bind_ok]
      rw [h3]
      rw [bind_ok]
      rw [h4]
      rw [bind_ok]
      change Std.bind (parse.views.ModuleViews.release_dependents mvv a3.deref a4.1 ar) _ = Result.ok w0
      rw [hrel']
      rw [bind_ok]
      change parse.views.ModuleViews.canonical_ranks_loop1 (bd.2) mvv (a4.2 bd.1) dp (a1.2 rn) a2 = ok w0
      exact (hcall () _ _ _ _ hcall1).2 hb' hqB
  exact key.2 hb hq

/-- `parse.views.Input.refresh_context_loop` records the spelling of each name in the context array. -/
theorem parse.views.Input.refresh_context_loop_src
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str)}
    {self : parse.Input} {names : Array (Option U32) 31#usize}
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmD : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmC : ∀ current, self.views.current = some current → FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Array (Option U32) 31#usize}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.refresh_context_loop iter self names).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.refresh_context_loop iter self names).entry q =
        ok (r, rest)) :
    parse.views.Input.refresh_context_loop iter self names = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.refresh_context_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      ((∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
          FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord
            (alloc.sync.Arc.deref fm).entries) →
        (∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
          FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
            (alloc.sync.Arc.deref fm).entries) →
        (∀ current, self.views.current = some current → FlatBaseOK GetKind.VecU64.kind.record self.views.closures) →
        AllReplies (LegalReply pureClosures own) q →
        parse.views.Input.refresh_context_loop iter self names = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str) × parse.Input ×
          Array (Option U32) 31#usize)
        (q : Cursor pureSignature) (w : Array (Option U32) 31#usize) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          ((∀ m, env.Environment.impl.name_map p.2.1.env = ok m → ∀ fm, m.flat = some fm →
              FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord
                (alloc.sync.Arc.deref fm).entries) →
            (∀ m, env.Environment.impl.decls p.2.1.env = ok m → ∀ fm, m.flat = some fm →
              FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
                (alloc.sync.Arc.deref fm).entries) →
            (∀ current, p.2.1.views.current = some current → FlatBaseOK GetKind.VecU64.kind.record p.2.1.views.closures) →
            AllReplies (LegalReply pureClosures own) q →
            parse.views.Input.refresh_context_loop p.1 p.2.1 p.2.2 = ok w)) _
      ?_ () (iter, self, names) q r rest h
    intro _ ⟨it, sl, na⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hN hD hC hq'
    dsimp only at hrun ⊢
    rw [parse.views.Input.refresh_context_loop]
    obtain ⟨nx, hnx, hrun⟩ := bind_lift_ok hrun
    obtain ⟨ao, ar⟩ := nx
    dsimp only at hrun ⊢
    cases ao with
    | none =>
      change Std.bind (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Str) it) _ = Result.ok w0
      rw [hnx]
      rw [bind_ok]
      change Result.ok na = Result.ok w0
      exact (MBody.evalWith_lift_ok hrun).1
    | some val =>
      obtain ⟨a1, midS, hspell, hrun⟩ := bind_body_ok hrun
      have hspell' : parse.views.Input.spelling sl val.2 = ok a1 :=
        parse.views.Input.spelling_src hN hD hC hq' hspell
      obtain ⟨pre, hpre⟩ := body_prefix _ _ hspell
      have hqS : AllReplies (LegalReply pureClosures own) midS := by
        rw [hpre] at hq'; exact allReplies_suffix hq'
      change Std.bind (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Str) it) _ = Result.ok w0
      rw [hnx]
      rw [bind_ok]
      change Std.bind (parse.views.Input.spelling sl val.2) _ = Result.ok w0
      rw [hspell']
      rw [bind_ok]
      change Std.bind (na.update val.1 a1) _ = Result.ok w0
      obtain ⟨a2, hupd, hrun⟩ := bind_lift_ok hrun
      rw [hupd]
      rw [bind_ok]
      have hcall1 : callCore () (ar, sl, a2) midS = ok (w0, mid0) := MBody.evalWith_call_ok hrun
      change parse.views.Input.refresh_context_loop ar sl a2 = ok w0
      exact (hcall () _ _ _ _ hcall1).2 hN hD hC hqS
  exact key.2 hfmN hfmD hfmC hq

/-- Replay the parent reads and ready-heap updates in the canonical rank initialization loop. -/
theorem parse.views.ModuleViews.canonical_ranks_loop0_src
    {mv : parse.views.ModuleViews} {current : Usize} {closure : alloc.vec.Vec U64}
    {indegree : alloc.vec.Vec Usize} {dependents : alloc.vec.Vec (alloc.vec.Vec Usize)}
    {ready : alloc.vec.Vec Usize} {idx : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize}
    (hp : FlatBaseOK GetKind.VecU32.kind.record mv.parents)
    (hn : FlatBaseOK GetKind.ArcStr.kind.record mv.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop0
        mv current closure indegree dependents ready idx).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop0
        mv current closure indegree dependents ready idx).entry q = ok (r, rest)) :
    parse.views.ModuleViews.canonical_ranks_loop0 mv current closure indegree dependents ready idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.canonical_ranks_loop0.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧
      (FlatBaseOK GetKind.VecU32.kind.record mv.parents →
        FlatBaseOK GetKind.ArcStr.kind.record mv.names → AllReplies (LegalReply pureClosures own) q →
        parse.views.ModuleViews.canonical_ranks_loop0 mv current closure indegree dependents ready idx = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : parse.views.ModuleViews × Usize × alloc.vec.Vec U64 × alloc.vec.Vec Usize ×
          alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize × Usize)
        (start : Cursor pureSignature)
        (out : alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize)
        (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (FlatBaseOK GetKind.VecU32.kind.record p.1.parents →
            FlatBaseOK GetKind.ArcStr.kind.record p.1.names →
            AllReplies (LegalReply pureClosures own) start →
            parse.views.ModuleViews.canonical_ranks_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1
              p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = ok out))
      _ ?_ () (mv, current, closure, indegree, dependents, ready, idx) q r rest h
    intro _ ⟨views, cur, bits, degrees, deps, heap, index⟩ callCore ih start out finish run
    have callPrefix := fun j args before value after hc => (ih j args before value after hc).1
    refine ⟨member_prefix callPrefix _ _ run, ?_⟩
    intro parentsOK namesOK legal
    rw [Kernel.parse.views.ModuleViews.canonical_ranks_loop0.eq_def]
    dsimp only at parentsOK namesOK run ⊢
    by_cases inRange : index ≤ cur
    · rw [dite_eq_left inRange] at run
      rw [ite_eq_left inRange]
      obtain ⟨wordIndex, wordIndexEq, run⟩ := bind_lift_ok run
      obtain ⟨word, wordEq, run⟩ := bind_lift_ok run
      obtain ⟨shift, shiftEq, run⟩ := bind_lift_ok run
      obtain ⟨bit, bitEq, run⟩ := bind_lift_ok run
      obtain ⟨masked, maskedEq, run⟩ := bind_lift_ok run
      rw [wordIndexEq, bind_ok, wordEq, bind_ok, shiftEq, bind_ok, bitEq, bind_ok, maskedEq, bind_ok]
      obtain ⟨updated, nextCursor, updateRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨used, consumed⟩ := member_prefix callPrefix _ _ updateRun
      have legalNext := allReplies_suffix (consumed ▸ legal)
      let advance (state : alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize) :=
        do
          let (degrees', deps', heap') := state
          let next ← lift (index.wrapping_add 1#usize)
          Kernel.parse.views.ModuleViews.canonical_ranks_loop0 views cur bits degrees' deps' heap' next
      change Std.bind _ advance = Result.ok out
      refine Eq.trans (congrArg (fun value => Std.bind value advance) (show _ = ok updated from ?_)) ?_
      · by_cases present : (masked != 0#u64) = true
        · rw [dite_eq_left present] at updateRun
          rw [ite_eq_left present]
          obtain ⟨parents, afterRead, readRun, updateRun⟩ := bind_body_ok updateRun
          have parentsEq : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.vec.VecU32.Insts.Leap_kernelStoragePageRecord views.parents index = ok parents :=
            storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src .VecU32 parentsOK legal readRun
          obtain ⟨used, consumed⟩ := body_prefix _ _ readRun
          have legalRead := allReplies_suffix (consumed ▸ legal)
          obtain ⟨deref, derefEq, updateRun⟩ := bind_lift_ok updateRun
          obtain ⟨added, addedEq, updateRun⟩ := bind_lift_ok updateRun
          obtain ⟨degMut, degMutEq, updateRun⟩ := bind_lift_ok updateRun
          obtain ⟨degree, degreeEq, updateRun⟩ := bind_lift_ok updateRun
          rw [parentsEq, bind_ok, derefEq, bind_ok]
          change Std.bind (Kernel.parse.views.add_dependents deref.1 parents.deref index) _ = Result.ok updated
          rw [addedEq, bind_ok, degMutEq, bind_ok]
          change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize)
            (degMut.2 parents.len) index) _ = Result.ok updated
          rw [degreeEq, bind_ok]
          obtain ⟨heapUpdate, afterHeap, heapRun, updateRun⟩ := MBody.evalWith_bind_ok updateRun
          let pack (state : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize) :=
            let (deps', heap') := state
            Result.ok (degMut.2 parents.len, deps', heap')
          change Std.bind _ pack = Result.ok updated
          refine Eq.trans (congrArg (fun value => Std.bind value pack) (show _ = ok heapUpdate from ?_)) ?_
          · by_cases zero : degree = 0#usize
            · rw [dite_eq_left zero] at heapRun
              rw [ite_eq_left zero]
              obtain ⟨heap', afterPush, pushRun, heapRun⟩ := bind_body_ok heapRun
              have pushEq := parse.views.ModuleViews.push_ready_src namesOK legalRead pushRun
              rw [pushEq, bind_ok]
              exact (MBody.evalWith_lift_ok heapRun).1
            · rw [dite_eq_right zero] at heapRun
              rw [ite_eq_right zero]
              exact (MBody.evalWith_lift_ok heapRun).1
          · rw [bind_ok]
            exact (MBody.evalWith_lift_ok updateRun).1
        · rw [dite_eq_right present] at updateRun
          rw [ite_eq_right present]
          exact (MBody.evalWith_lift_ok updateRun).1
      · rw [bind_ok]
        obtain ⟨degrees', deps', heap'⟩ := updated
        obtain ⟨nextIndex, nextIndexEq, run⟩ := bind_lift_ok run
        change Std.bind (lift (index.wrapping_add 1#usize)) _ = Result.ok out
        rw [nextIndexEq, bind_ok]
        exact (ih () (views, cur, bits, degrees', deps', heap', nextIndex) nextCursor out finish
          (MBody.evalWith_call_ok run)).2 parentsOK namesOK legalNext
    · rw [dite_eq_right inRange] at run
      rw [ite_eq_right inRange]
      exact (MBody.evalWith_lift_ok run).1
  exact replay.2 hp hn hq

/-- Replay the spelling lookups used to refresh the input's checking context. -/
theorem parse.views.Input.refresh_context_src {self : parse.Input} {force : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : parse.Input}
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmD : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmC : ∀ current, self.views.current = some current → FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.refresh_context self force).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.refresh_context self force).entry q = ok (r, rest)) :
    parse.views.Input.refresh_context self force = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.refresh_context.eq_body] at h
  unfold Kernel.parse.views.Input.refresh_context
  obtain ⟨spellings, spellingsEq, h⟩ := body_bind_lift_ok h
  obtain ⟨iterator, iteratorEq, h⟩ := body_bind_lift_ok h
  obtain ⟨enumerated, enumerateEq, h⟩ := body_bind_lift_ok h
  obtain ⟨names, _, loopRun, h⟩ := body_bind_ok h
  have loopEq := parse.views.Input.refresh_context_loop_src hfmN hfmD hfmC hq loopRun
  change Std.bind (lift synthetic.SPELLINGS.to_slice) _ = Result.ok r
  rw [spellingsEq, bind_ok, iteratorEq, bind_ok, enumerateEq, bind_ok, loopEq, bind_ok]
  exact (body_lift_ok h).1

/-! `parse.views.prop_cheap`'s three walks: each round is a `view_node` of the term's store and a tail
recursion on the binder's body (loop 0: `Pi`), the application head (loop 1: `App`, counting the
arguments), and the argument spine (loop 2: `Pi`, bounded by the argument count). -/

/-- `parse.views.prop_cheap_loop0` walks `Pi` binders down to the head. -/
theorem parse.views.prop_cheap_loop0_src {t : term.Terms} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop0 t e).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop0 t e).entry q = ok (r, rest)) :
    parse.views.prop_cheap_loop0 t e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop0.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF t.scope.packed → ArenaWF t.scope.extra →
        AllReplies (LegalReply pureClosures own) q →
          parse.views.prop_cheap_loop0 t e = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : term.Terms × U32) (q : Cursor pureSignature) (w : U32)
        (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra →
            AllReplies (LegalReply pureClosures own) q →
              parse.views.prop_cheap_loop0 p.1 p.2 = ok w)) _ ?_ () (t, e) q r rest h
    intro _ ⟨src, hd⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hwe' hq'
    rw [Kernel.parse.views.prop_cheap_loop0.eq_def]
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
    | Pi _ body => exact (hcall () (src, body) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hwe' hq1
    | Bound _ => exact (MBody.evalWith_lift_ok hrun).1
    | Free _ => exact (MBody.evalWith_lift_ok hrun).1
    | «Sort» _ => exact (MBody.evalWith_lift_ok hrun).1
    | Const _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | App _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Lam _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Let _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Proj _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Nat => exact (MBody.evalWith_lift_ok hrun).1
    | Str | ByteArray => exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hwe hq

/-- `parse.views.prop_cheap_loop1` walks the application head, counting the arguments it passes. -/
theorem parse.views.prop_cheap_loop1_src {t : term.Terms} {e : U32} {args : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × Usize}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop1 t e args).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop1 t e args).entry q = ok (r, rest)) :
    parse.views.prop_cheap_loop1 t e args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop1.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF t.scope.packed → ArenaWF t.scope.extra →
        AllReplies (LegalReply pureClosures own) q →
          parse.views.prop_cheap_loop1 t e args = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : term.Terms × U32 × Usize) (q : Cursor pureSignature)
        (w : U32 × Usize) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra →
            AllReplies (LegalReply pureClosures own) q →
              parse.views.prop_cheap_loop1 p.1 p.2.1 p.2.2 = ok w)) _ ?_ () (t, e, args) q r rest h
    intro _ ⟨src, hd, ag⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hwe' hq'
    rw [Kernel.parse.views.prop_cheap_loop1.eq_def]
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
    | App f _ =>
      dsimp only at hrun ⊢
      obtain ⟨a2, ha2, hrun⟩ := bind_lift_ok hrun
      rw [ha2, bind_ok]
      exact (hcall () (src, f, a2) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hwe' hq1
    | Bound _ => exact (MBody.evalWith_lift_ok hrun).1
    | Free _ => exact (MBody.evalWith_lift_ok hrun).1
    | «Sort» _ => exact (MBody.evalWith_lift_ok hrun).1
    | Const _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Lam _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Pi _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Let _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Proj _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
    | Nat => exact (MBody.evalWith_lift_ok hrun).1
    | Str | ByteArray => exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hwe hq

/-- `parse.views.prop_cheap_loop2` walks `args` `Pi` binders of the argument spine; when the count runs
out or the node is not a `Pi` it returns `inr` of the node it stopped at. -/
theorem parse.views.prop_cheap_loop2_src {t : term.Terms} {args : Usize} {p : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Unit ⊕ U32}
    (hw : ArenaWF t.scope.packed) (hwe : ArenaWF t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop2 t args p).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop2 t args p).entry q = ok (r, rest)) :
    parse.views.prop_cheap_loop2 t args p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.prop_cheap_loop2.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF t.scope.packed → ArenaWF t.scope.extra →
        AllReplies (LegalReply pureClosures own) q →
          parse.views.prop_cheap_loop2 t args p = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : term.Terms × Usize × U32) (q : Cursor pureSignature)
        (w : Unit ⊕ U32) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1.scope.packed → ArenaWF p.1.scope.extra →
            AllReplies (LegalReply pureClosures own) q →
              parse.views.prop_cheap_loop2 p.1 p.2.1 p.2.2 = ok w)) _ ?_ () (t, args, p) q r rest h
    intro _ ⟨src, ag, hd⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hwe' hq'
    rw [Kernel.parse.views.prop_cheap_loop2.eq_def]
    by_cases hgt : ag > 0#usize
    · rw [dite_eq_left hgt] at hrun
      rw [ite_eq_left hgt]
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
      | Pi _ body =>
        dsimp only at hrun ⊢
        obtain ⟨a2, ha2, hrun⟩ := bind_lift_ok hrun
        rw [ha2, bind_ok]
        exact (hcall () (src, a2, body) _ _ _ (MBody.evalWith_call_ok hrun)).2 hw' hwe' hq1
      | Bound _ => exact (MBody.evalWith_lift_ok hrun).1
      | Free _ => exact (MBody.evalWith_lift_ok hrun).1
      | «Sort» _ => exact (MBody.evalWith_lift_ok hrun).1
      | Const _ _ => exact (MBody.evalWith_lift_ok hrun).1
      | App _ _ => exact (MBody.evalWith_lift_ok hrun).1
      | Lam _ _ => exact (MBody.evalWith_lift_ok hrun).1
      | Let _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
      | Proj _ _ _ => exact (MBody.evalWith_lift_ok hrun).1
      | Nat => exact (MBody.evalWith_lift_ok hrun).1
      | Str | ByteArray => exact (MBody.evalWith_lift_ok hrun).1
    · rw [dite_eq_right hgt] at hrun
      rw [ite_eq_right hgt]
      exact (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hwe hq

end Leap.Host.Transfer
