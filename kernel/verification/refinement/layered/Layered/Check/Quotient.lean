import Layered.Check.QuotientSteps
import Layered.Check.Checker

/-!
# Quotient Signatures (`quotient.rs`: `check_quotient_type`)

An accepted quotient declaration's type is, as a raw term, exactly the canonical signature of
`Quot`, `Quot.mk`, `Quot.lift` or `Quot.ind` over the declaration's universe levels.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `{α : Sort u} → α → α → Prop` below `α`: the relation type `α → α → Prop`. -/
def quotRelRaw : RawTerm := .pi (.bound 0) (.pi (.bound 1) (.sort 0#u32))

/-- `Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort (max 1 u)`. -/
def quotTypeRaw (u w : U32) : RawTerm := .pi (.sort u) (.pi quotRelRaw (.sort w))

/-- `Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → @Quot α r`. -/
def quotCtorRaw (quot u : U32) : RawTerm :=
  .pi (.sort u) (.pi quotRelRaw (.pi (.bound 1) (.app (.app (.const quot [u]) (.bound 2)) (.bound 1))))

/-- `Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
(∀ a b, r a b → f a = f b) → @Quot α r → β`. -/
def quotLiftRaw (quot eq u v : U32) : RawTerm :=
  .pi (.sort u) (.pi quotRelRaw (.pi (.sort v) (.pi (.pi (.bound 2) (.bound 1))
    (.pi (.pi (.bound 3) (.pi (.bound 4) (.pi (.app (.app (.bound 4) (.bound 1)) (.bound 0))
      (.app (.app (.app (.const eq [v]) (.bound 4)) (.app (.bound 3) (.bound 2)))
        (.app (.bound 3) (.bound 1))))))
      (.pi (.app (.app (.const quot [u]) (.bound 4)) (.bound 3)) (.bound 3))))))

/-- `Quot.ind.{u} : {α : Sort u} → {r : α → α → Prop} → {β : @Quot α r → Prop} →
(∀ a, β (@Quot.mk α r a)) → ∀ q, β q`. -/
def quotIndRaw (quot mk u : U32) : RawTerm :=
  .pi (.sort u) (.pi quotRelRaw (.pi (.pi (.app (.app (.const quot [u]) (.bound 1)) (.bound 0)) (.sort 0#u32))
    (.pi (.pi (.bound 2) (.app (.bound 1) (.app (.app (.app (.const mk [u]) (.bound 3)) (.bound 2)) (.bound 0))))
      (.pi (.app (.app (.const quot [u]) (.bound 3)) (.bound 2)) (.app (.bound 2) (.bound 0))))))

/-- The canonical signature of quotient constant `kind`. -/
def quotSigRaw (kind : Str) (quot mk eq u v w : U32) : RawTerm :=
  if kind = toStr "type" then quotTypeRaw u w
  else if kind = toStr "ctor" then quotCtorRaw quot u
  else if kind = toStr "lift" then quotLiftRaw quot eq u v
  else quotIndRaw quot mk u

@[simp] theorem to_slice_make_val {α : Type} {n : Usize} {l : List α} {h : l.length = n.val} :
    (Array.to_slice (Array.make n l h)).val = l := by
  simp [Array.val_to_slice, Array.make]

theorem str_eq_ok {a b : Str} {r : Bool} (h : Str.Insts.CoreCmpPartialEqStr.eq a b = Result.ok r) :
    r = decide (a = b) := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq at h
  exact (Result.ok_injective h).symm

/-- Membership in a concrete list of recorded handles. -/
macro "qmem" : tactic => `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- Closes binders over pairwise distinct concrete locals. -/
macro "qclose" : tactic => `(tactic|
  simp (disch := omega) only [bindRaw, binderRaw, List.foldr, List.foldl, RawTerm.close,
    u32_eq_false, eq_self, ↓reduceIte, Nat.reduceAdd, to_slice_make_val, quotTypeRaw, quotCtorRaw, quotLiftRaw, quotIndRaw, quotRelRaw])

/-- Two concrete handles' raw terms, for the selected `expected` signature. -/
private def SigOK (ck0 ck : check.Checker) (tBase : term.Terms) (ty expected : U32) (T E : RawTerm) : Prop :=
  Grown ck0 ck ∧ ck.en.locals.val ≠ [] ∧ TermArenasExtend tBase.scope ck.en.t.scope ∧
    ScopeOnly tBase ck.en.t ∧ StoreOK ck.en.t.u.levels ck.en.t.scope ∧ RawTermDenotes (termCell ck.en.t.scope) ty T ∧
    RawTermDenotes (termCell ck.en.t.scope) expected E

#decompose quotient.check_quotient_type QuotC.split
  letAt 15 (branch 1 (afterLets (branch 1 (afterLets (branch 1 (full)))))) => QuotC.indArm
  letAt 15 (branch 1 (afterLets (branch 1 (afterLets (branch 0 (full)))))) => QuotC.liftArm
  letAt 15 (branch 1 (afterLets (branch 0 (full)))) => QuotC.ctorArm
  letAt 15 (branch 0 (full)) => QuotC.typeArm

/-- The handles `check_quotient_type` builds before choosing the signature: `Sort u`, `Prop`, the locals
`α`, `a`, `b`, `r` at `x0 … x3`, the relation type, `Quot` and `@Quot α r`. -/
private abbrev QuotRs (d : env.Decl) (T : RawTerm) (quot u su prop alpha a b rt rel q q1 x0 x1 x2 x3 : U32) :
    List (U32 × RawTerm) :=
  [(q1, [RawTerm.free x0, .free x3].foldl .app (.const quot [u])), (q, .const quot [u]), (rel, .free x3),
    (rt, bindRaw false [(x1, .free x0), (x2, .free x0)] (.sort 0#u32)), (b, .free x2), (a, .free x1),
    (alpha, .free x0), (prop, .sort 0#u32), (su, .sort u), (d.ty, T)]

/-- The locals `α`, `a`, `b`, `r` with their types. -/
private abbrev QuotVs (u alpha a b rel x0 x1 x2 x3 : U32) : List (U32 × (U32 × RawTerm)) :=
  [(rel, (x3, bindRaw false [(x1, .free x0), (x2, .free x0)] (.sort 0#u32))), (b, (x2, .free x0)),
    (a, (x1, .free x0)), (alpha, (x0, .sort u))]

private theorem quot_type_arm {ck ck5 ck6 : check.Checker} {d : env.Decl} {T : RawTerm} {tBase t5 : term.Terms}
    {quot u w su prop alpha a b rt rel q q1 x0 x1 x2 x3 expected : U32}
    (gA : Grown ck ck5)
    (Q9 : QS tBase t5 ck5.en.locals (QuotRs d T quot u su prop alpha a b rt rel q q1 x0 x1 x2 x3)
      (QuotVs u alpha a b rel x0 x1 x2 x3))
    (e1 : x1.val = x0.val + 1)
    (hbr : QuotC.typeArm w alpha rel ck5 t5 = Result.ok (ck6, expected)) :
    SigOK ck ck6 tBase d.ty expected T (quotTypeRaw u w) := by
  unfold QuotC.typeArm at hbr
  simp only [lift, bind_ok] at hbr
  obtain ⟨⟨sw, t6⟩, hsw, hbr⟩ := bind_eq_ok hbr
  have R0 := qs_node (n := .Sort w) (r := .sort w) Q9 rfl hsw
  obtain ⟨⟨e7, ck7⟩, h10, hbr⟩ := bind_eq_ok hbr
  cases Result.ok_injective hbr
  obtain ⟨_, Q10, gQ10, _⟩ := qs_bind (ck := { ck5 with en := { ck5.en with t := t6 } })
    (xs := [(x0, .sort u), (x3, bindRaw false [(x1, .free x0), (x2, .free x0)] (.sort 0#u32))]) R0
    (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil)) (by simp)
    (by qmem) h10
  refine ⟨(gA.withT t6).trans gQ10,
      (fun hnil => by
        obtain ⟨_, _, _, hloc, _⟩ := Q10.vars (alpha, (x0, RawTerm.sort u)) (by qmem)
        rw [hnil] at hloc; simp at hloc), Q10.ext, Q10.scope, Q10.ok, Q10.raws (d.ty, T) (by qmem), ?_⟩
  have hE := Q10.raws _ (List.Mem.head _)
  convert hE using 1
  qclose

private theorem quot_ctor_arm {ck ck5 ck6 : check.Checker} {d : env.Decl} {T : RawTerm} {tBase t5 : term.Terms}
    {quot u su prop alpha a b rt rel q q1 x0 x1 x2 x3 expected : U32}
    (gA : Grown ck ck5)
    (Q9 : QS tBase t5 ck5.en.locals (QuotRs d T quot u su prop alpha a b rt rel q q1 x0 x1 x2 x3)
      (QuotVs u alpha a b rel x0 x1 x2 x3))
    (e1 : x1.val = x0.val + 1) (e2 : x2.val = x0.val + 2) (e3 : x3.val = x0.val + 3)
    (hbr : QuotC.ctorArm alpha a rel ck5 q1 t5 = Result.ok (ck6, expected)) :
    SigOK ck ck6 tBase d.ty expected T (quotCtorRaw quot u) := by
  unfold QuotC.ctorArm at hbr
  simp only [lift, bind_ok] at hbr
  obtain ⟨⟨e7, ck7⟩, h10, hbr⟩ := bind_eq_ok hbr
  cases Result.ok_injective hbr
  obtain ⟨_, Q10, gQ10, _⟩ := qs_bind (ck := { ck5 with en := { ck5.en with t := t5 } })
    (xs := [(x0, .sort u), (x3, bindRaw false [(x1, .free x0), (x2, .free x0)] (.sort 0#u32)),
      (x1, .free x0)]) Q9
    (by simp only [to_slice_make_val]
        exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) (by simp)
    (by qmem) h10
  refine ⟨(gA.withT t5).trans gQ10,
    (fun hnil => by
      obtain ⟨_, _, _, hloc, _⟩ := Q10.vars (alpha, (x0, RawTerm.sort u)) (by qmem)
      rw [hnil] at hloc; simp at hloc), Q10.ext, Q10.scope, Q10.ok, Q10.raws (d.ty, T) (by qmem), ?_⟩
  have hE := Q10.raws _ (List.Mem.head _)
  convert hE using 1
  qclose

private theorem quot_lift_arm {ck ck5 ck6 : check.Checker} {d : env.Decl} {T : RawTerm} {tBase t5 : term.Terms}
    {quot eq u v su prop alpha a b rt rel q q1 x0 x1 x2 x3 expected : U32}
    (gA : Grown ck ck5)
    (Q9 : QS tBase t5 ck5.en.locals (QuotRs d T quot u su prop alpha a b rt rel q q1 x0 x1 x2 x3)
      (QuotVs u alpha a b rel x0 x1 x2 x3))
    (e1 : x1.val = x0.val + 1) (e2 : x2.val = x0.val + 2) (e3 : x3.val = x0.val + 3)
    (e5 : ck5.en.locals.val.length = x0.val + 4)
    (hbr : QuotC.liftArm eq v alpha a b rel ck5 q1 t5 = Result.ok (ck6, expected)) :
    SigOK ck ck6 tBase d.ty expected T (quotLiftRaw quot eq u v) := by
  unfold QuotC.liftArm at hbr
  simp only [lift, bind_ok] at hbr
  obtain ⟨⟨sv, t4⟩, g1, hbr⟩ := bind_eq_ok hbr
  have R1 := qs_node (n := .Sort v) (r := .sort v) Q9 rfl g1
  obtain ⟨⟨beta, ck7⟩, g2, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x4, hx4, hl7, R2, gR2, _⟩ :=
    qs_local (ck := { ck5 with en := { ck5.en with t := t4 } }) R1 (by qmem) g2
  obtain ⟨⟨ft, ck8⟩, g3, hbr⟩ := bind_eq_ok hbr
  obtain ⟨hl8, R3, gR3, _⟩ := qs_bind (ck := ck7) (xs := [(x1, .free x0)]) R2
    (by simp only [to_slice_make_val]; exact .cons (by qmem) .nil) (by simp) (by qmem) g3
  obtain ⟨⟨f, ck9⟩, g4, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x5, hx5, hl9, R4, gR4, _⟩ := qs_local (ck := ck8) R3 (by qmem) g4
  obtain ⟨⟨rab, t5⟩, g5, hbr⟩ := bind_eq_ok hbr
  have R5 := qs_apps R4 (by qmem)
    (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil)) g5
  obtain ⟨⟨hh, ck10⟩, g6, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x6, hx6, hl10, R6, gR6, _⟩ :=
    qs_local (ck := { ck9 with en := { ck9.en with t := t5 } }) R5 (by qmem) g6
  obtain ⟨⟨fa, t6⟩, g7, hbr⟩ := bind_eq_ok hbr
  have R7 := qs_app R6 (by qmem) (by qmem) g7
  obtain ⟨⟨fb, t7⟩, g8, hbr⟩ := bind_eq_ok hbr
  have R8 := qs_app R7 (by qmem) (by qmem) g8
  obtain ⟨⟨eq1, t8⟩, g9, hbr⟩ := bind_eq_ok hbr
  have R9 := qs_constant R8 g9
  obtain ⟨⟨eq2, t9⟩, g10, hbr⟩ := bind_eq_ok hbr
  have R10 := qs_apps R9 (by qmem)
    (by simp only [to_slice_make_val]
        exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) g10
  obtain ⟨⟨ht, ck11⟩, g11, hbr⟩ := bind_eq_ok hbr
  obtain ⟨hl11, R11, gR11, _⟩ := qs_bind (ck := { ck10 with en := { ck10.en with t := t9 } })
    (xs := [(x1, .free x0), (x2, .free x0),
      (x6, [RawTerm.free x1, .free x2].foldl .app (.free x3))]) R10
    (by simp only [to_slice_make_val]
        exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) (by simp)
    (by qmem) g11
  obtain ⟨⟨h1', ck12⟩, g12, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x7, hx7, hl12, R12, gR12, _⟩ := qs_local (ck := ck11) R11 (by qmem) g12
  obtain ⟨⟨xx, ck13⟩, g13, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x8, hx8, hl13, R13, gR13, _⟩ := qs_local (ck := ck12) R12 (by qmem) g13
  obtain ⟨⟨e14, ck14⟩, g14, hbr⟩ := bind_eq_ok hbr
  cases Result.ok_injective hbr
  obtain ⟨_, R14, gR14, _⟩ := qs_bind (ck := ck13)
    (xs := [(x0, .sort u), (x3, bindRaw false [(x1, .free x0), (x2, .free x0)] (.sort 0#u32)),
      (x4, .sort v), (x5, bindRaw false [(x1, .free x0)] (.free x4)),
      (x7, bindRaw false [(x1, .free x0), (x2, .free x0),
        (x6, [RawTerm.free x1, .free x2].foldl .app (.free x3))]
        ([RawTerm.free x4, .app (.free x5) (.free x1), .app (.free x5) (.free x2)].foldl .app
          (.const eq (Array.to_slice (Array.make 1#usize [v])).val))),
      (x8, [RawTerm.free x0, .free x3].foldl .app (.const quot [u]))]) R13
    (by simp only [to_slice_make_val]
        exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) (.cons (by qmem)
          (.cons (by qmem) (.cons (by qmem) .nil)))))) (by simp)
    (by qmem) g14
  refine ⟨((((((((((gA.withT t4).trans gR2).trans gR3).trans gR4).withT t5).trans gR6).withT t9).trans
    gR11).trans gR12).trans gR13).trans gR14,
  (fun hnil => by
    obtain ⟨_, _, _, hloc, _⟩ := R14.vars (alpha, (x0, RawTerm.sort u)) (by qmem)
    rw [hnil] at hloc; simp at hloc), R14.ext, R14.scope, R14.ok, R14.raws (d.ty, T) (by qmem), ?_⟩
  have hE := R14.raws _ (List.Mem.head _)
  have e8 : ck8.en.locals.val.length = ck7.en.locals.val.length := by rw [hl8]
  have e11 : ck11.en.locals.val.length = ck10.en.locals.val.length := by rw [hl11]
  have f4 : x4.val = ck5.en.locals.val.length := hx4
  have f7 : ck7.en.locals.val.length = ck5.en.locals.val.length + 1 := hl7
  have f6 : x6.val = ck9.en.locals.val.length := hx6
  have f10 : ck10.en.locals.val.length = ck9.en.locals.val.length + 1 := hl10
  convert hE using 1
  qclose

private theorem quot_ind_arm {ck ck5 ck6 : check.Checker} {d : env.Decl} {T : RawTerm} {tBase t5 : term.Terms}
    {kind : Str} {quot mk u su prop alpha a b rt rel q q1 x0 x1 x2 x3 expected : U32}
    (gA : Grown ck ck5)
    (Q9 : QS tBase t5 ck5.en.locals (QuotRs d T quot u su prop alpha a b rt rel q q1 x0 x1 x2 x3)
      (QuotVs u alpha a b rel x0 x1 x2 x3))
    (e1 : x1.val = x0.val + 1) (e2 : x2.val = x0.val + 2) (e3 : x3.val = x0.val + 3)
    (e5 : ck5.en.locals.val.length = x0.val + 4)
    (hbr : QuotC.indArm kind mk u prop alpha a rel ck5 q1 t5 = Result.ok (ck6, expected)) :
    SigOK ck ck6 tBase d.ty expected T (quotIndRaw quot mk u) := by
  unfold QuotC.indArm at hbr
  simp only [lift, bind_ok] at hbr
  obtain ⟨b4, hb4, hbr⟩ := bind_eq_ok hbr
  obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
  obtain ⟨⟨xx, ck7⟩, g1, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x4, hx4, hl7, R1, gR1, _⟩ :=
    qs_local (ck := { ck5 with en := { ck5.en with t := t5 } }) Q9 (by qmem) g1
  obtain ⟨⟨bt, ck8⟩, g2, hbr⟩ := bind_eq_ok hbr
  obtain ⟨hl8, R2, gR2, _⟩ := qs_bind (ck := ck7)
    (xs := [(x4, [RawTerm.free x0, .free x3].foldl .app (.const quot [u]))]) R1
    (by simp only [to_slice_make_val]; exact .cons (by qmem) .nil) (by simp) (by qmem) g2
  obtain ⟨⟨beta, ck9⟩, g3, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x5, hx5, hl9, R3, gR3, _⟩ := qs_local (ck := ck8) R2 (by qmem) g3
  obtain ⟨⟨ctor, t4⟩, g4, hbr⟩ := bind_eq_ok hbr
  have R4 := qs_constant R3 g4
  obtain ⟨⟨ctor1, t5⟩, g5, hbr⟩ := bind_eq_ok hbr
  have R5 := qs_apps R4 (by qmem)
    (by simp only [to_slice_make_val]
        exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) g5
  obtain ⟨⟨ba, t6⟩, g6, hbr⟩ := bind_eq_ok hbr
  have R6 := qs_app R5 (by qmem) (by qmem) g6
  obtain ⟨⟨ht, ck10⟩, g7, hbr⟩ := bind_eq_ok hbr
  obtain ⟨hl10, R7, gR7, _⟩ := qs_bind (ck := { ck9 with en := { ck9.en with t := t6 } })
    (xs := [(x1, .free x0)]) R6
    (by simp only [to_slice_make_val]; exact .cons (by qmem) .nil) (by simp) (by qmem) g7
  obtain ⟨⟨hh, ck11⟩, g8, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x6, hx6, hl11, R8, gR8, _⟩ := qs_local (ck := ck10) R7 (by qmem) g8
  obtain ⟨⟨xx1, ck12⟩, g9, hbr⟩ := bind_eq_ok hbr
  obtain ⟨x7, hx7, hl12, R9, gR9, _⟩ := qs_local (ck := ck11) R8 (by qmem) g9
  obtain ⟨⟨bx, t7⟩, g10, hbr⟩ := bind_eq_ok hbr
  have R10 := qs_app R9 (by qmem) (by qmem) g10
  obtain ⟨⟨e13, ck13⟩, g11, hbr⟩ := bind_eq_ok hbr
  cases Result.ok_injective hbr
  obtain ⟨_, R11, gR11, _⟩ := qs_bind (ck := { ck12 with en := { ck12.en with t := t7 } })
    (xs := [(x0, .sort u), (x3, bindRaw false [(x1, .free x0), (x2, .free x0)] (.sort 0#u32)),
      (x5, bindRaw false [(x4, [RawTerm.free x0, .free x3].foldl .app (.const quot [u]))] (.sort 0#u32)),
      (x6, bindRaw false [(x1, .free x0)]
        (.app (.free x5) ([RawTerm.free x0, .free x3, .free x1].foldl .app
          (.const mk (Array.to_slice (Array.make 1#usize [u])).val)))),
      (x7, [RawTerm.free x0, .free x3].foldl .app (.const quot [u]))]) R10
    (by simp only [to_slice_make_val]
        exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) (.cons (by qmem)
          (.cons (by qmem) .nil))))) (by simp)
    (by qmem) g11
  refine ⟨(((((((((gA.withT t5).trans gR1).trans gR2).trans gR3).withT t6).trans gR7).trans gR8).trans
    gR9).withT t7).trans gR11,
  (fun hnil => by
    obtain ⟨_, _, _, hloc, _⟩ := R11.vars (alpha, (x0, RawTerm.sort u)) (by qmem)
    rw [hnil] at hloc; simp at hloc), R11.ext, R11.scope, R11.ok, R11.raws (d.ty, T) (by qmem), ?_⟩
  have hE := R11.raws _ (List.Mem.head _)
  have e8 : ck8.en.locals.val.length = ck7.en.locals.val.length := by rw [hl8]
  have e10 : ck10.en.locals.val.length = ck9.en.locals.val.length := by rw [hl10]
  have f4 : x4.val = ck5.en.locals.val.length := hx4
  have f7 : ck7.en.locals.val.length = ck5.en.locals.val.length + 1 := hl7
  convert hE using 1
  qclose

private theorem succ_is_level_q {a b : term.Terms} {u v : U32}
    (h : a.succ u = .ok (v, b)) : a.level (.Succ u) = .ok (v, b) := by
  unfold term.Terms.succ term.Universes.succ at h
  unfold term.Terms.level
  exact h

/-- `check_quotient_type` (`quotient.rs:285-350`) on every verdict: the checker interns `1` and `max 1 u`,
builds the expected signature by scope writes and locals, then either refuses a type of another shape,
returning that checker, or the declared type is the canonical quotient signature and the result is the
type's `infer_sort` on that checker, accepting exactly when `infer_sort` does. -/
theorem check_quotient_type_frame {ck ck' : check.Checker} {d : env.Decl} {kind : Str}
    {quot mk eq u v : U32} {T : RawTerm} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hwf : LevelArenaWF ck.en.t.u.levels) (hinst : InstOK ck.en.t)
    (hty : RawTermDenotes (termCell ck.en.t.scope) d.ty T)
    (h : quotient.check_quotient_type ck d kind quot mk eq u v = Result.ok (r, ck')) :
    ∃ one w ck6, Grown ck ck6 ∧ ck6.en.locals.val ≠ [] ∧ TermArenasExtend ck.en.t.scope ck6.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck6.en.t.u.levels ∧
      StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧ InstOK ck6.en.t ∧
      arenaCell ck6.en.t.u.levels one.val = some (.Succ 0#u32) ∧
      arenaCell ck6.en.t.u.levels w.val = some (.Max one u) ∧
      RawTermDenotes (termCell ck6.en.t.scope) d.ty T ∧
      ((ck' = ck6 ∧ ∃ e, r = .Err e) ∨
        (T = quotSigRaw kind quot mk eq u v w ∧ ∃ r', check.Checker.infer_sort ck6 d.ty true = Result.ok (r', ck') ∧
          (r = .Ok () → ∃ l, r' = .Ok l))) := by
  rw [QuotC.split] at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨one, t0⟩, hone, h⟩ := bind_eq_ok h
  obtain ⟨hshape0, hok0, hwf0, hinst0, hlv0, hcellOne⟩ :=
    terms_level_ok hok hwf hinst (succ_is_level_q hone)
  obtain ⟨⟨w, t1⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨hshape1, hok1, hwf1, hinst1, hlv1, hcellW⟩ :=
    terms_level_ok hok0 hwf0 hinst0 hw
  have hscope1 : t1.scope = ck.en.t.scope := by rw [hshape1, hshape0]
  have hlvExt : ArenaExtends ck.en.t.u.levels t1.u.levels := hlv0.trans hlv1
  have hcellOne1 : arenaCell t1.u.levels one.val = some (.Succ 0#u32) := hlv1 _ _ hcellOne
  have Q0 : QS t1 t1 ck.en.locals [(d.ty, T)] [] := by
    refine ⟨hok1, fun p hp => ?_, fun p hp => ?_, TermArenasExtend.refl _, ScopeOnly.refl _⟩
    · cases hp with
      | head => exact hscope1.symm ▸ hty
      | tail _ hp => cases hp
    · cases hp
  obtain ⟨⟨su, t2⟩, h1, h⟩ := bind_eq_ok h
  have Q1 := qs_node (n := .Sort u) (r := .sort u) Q0 rfl h1
  obtain ⟨⟨prop, t3⟩, h2, h⟩ := bind_eq_ok h
  have Q2 := qs_node (n := .Sort 0#u32) (r := .sort 0#u32) Q1 rfl h2
  obtain ⟨⟨alpha, ck1⟩, h3, h⟩ := bind_eq_ok h
  obtain ⟨x0, hx0, hl1, Q3, gQ3, _⟩ := qs_local (ck := { ck with en := { ck.en with t := t3 } }) Q2 (by qmem) h3
  obtain ⟨⟨a, ck2⟩, h4, h⟩ := bind_eq_ok h
  obtain ⟨x1, hx1, hl2, Q4, gQ4, _⟩ := qs_local (ck := ck1) Q3 (by qmem) h4
  obtain ⟨⟨b, ck3⟩, h5, h⟩ := bind_eq_ok h
  obtain ⟨x2, hx2, hl3, Q5, gQ5, _⟩ := qs_local (ck := ck2) Q4 (by qmem) h5
  obtain ⟨⟨rt, ck4⟩, h6, h⟩ := bind_eq_ok h
  obtain ⟨hl4, Q6, gQ6, _⟩ := qs_bind (ck := ck3) (xs := [(x1, .free x0), (x2, .free x0)]) Q5
    (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil)) (by simp)
    (by qmem) h6
  obtain ⟨⟨rel, ck5⟩, h7, h⟩ := bind_eq_ok h
  obtain ⟨x3, hx3, hl5, Q7, gQ7, _⟩ := qs_local (ck := ck4) Q6 (by qmem) h7
  obtain ⟨⟨q, t4⟩, h8, h⟩ := bind_eq_ok h
  have Q8 := qs_constant Q7 h8
  obtain ⟨⟨q1, t5⟩, h9, h⟩ := bind_eq_ok h
  have Q9 := qs_apps Q8 (by qmem)
    (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil)) h9
  simp only [to_slice_make_val] at Q9
  have e0 : x0.val = ck.en.locals.val.length := hx0
  have e1 : ck1.en.locals.val.length = ck.en.locals.val.length + 1 := hl1
  have e4 : ck4.en.locals.val.length = ck3.en.locals.val.length := by rw [hl4]
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  have hk1 := str_eq_ok hb1
  obtain ⟨⟨ck6, expected⟩, hbr, h⟩ := bind_eq_ok h
  have gA : Grown ck ck5 :=
    ((((((Grown.refl ck).withT t3).trans gQ3).trans gQ4).trans gQ5).trans gQ6).trans gQ7
  have e2 : x2.val = x0.val + 2 := by omega
  have e3 : x3.val = x0.val + 3 := by omega
  have e5 : ck5.en.locals.val.length = x0.val + 4 := by omega
  replace e1 : x1.val = x0.val + 1 := by omega
  have key : SigOK ck ck6 t1 d.ty expected T (quotSigRaw kind quot mk eq u v w) := by
    split at hbr
    · rename_i hb
      have hk : kind = toStr "type" := by simpa [hb] using hk1
      simp only [quotSigRaw, hk, eq_self, ↓reduceIte]
      exact quot_type_arm gA Q9 e1 hbr
    · rename_i hb
      have hkt : kind ≠ toStr "type" := by simpa [hb] using hk1
      obtain ⟨b2, hb2, hbr⟩ := bind_eq_ok hbr
      have hk2 := str_eq_ok hb2
      split at hbr
      · rename_i hb'
        have hk : kind = toStr "ctor" := by simpa [hb'] using hk2
        simp only [quotSigRaw, hkt, ↓reduceIte]
        simp only [hk, eq_self, ↓reduceIte]
        exact quot_ctor_arm gA Q9 e1 e2 e3 hbr
      · rename_i hb'
        have hkc : kind ≠ toStr "ctor" := by simpa [hb'] using hk2
        obtain ⟨b3, hb3, hbr⟩ := bind_eq_ok hbr
        have hk3 := str_eq_ok hb3
        split at hbr
        · rename_i hb''
          have hk : kind = toStr "lift" := by simpa [hb''] using hk3
          simp only [quotSigRaw, hkt, hkc, ↓reduceIte]
          simp only [hk, eq_self, ↓reduceIte]
          exact quot_lift_arm gA Q9 e1 e2 e3 e5 hbr
        · rename_i hb''
          have hkl : kind ≠ toStr "lift" := by simpa [hb''] using hk3
          simp only [quotSigRaw, hkt, hkc, hkl, ↓reduceIte]
          exact quot_ind_arm gA Q9 e1 e2 e3 e5 hbr
  obtain ⟨hg6, hne6, hxk, hsk, hok6, hT6, hE6⟩ := key
  have hu6 : ck6.en.t.u = t1.u := hsk.u
  have hwf6 : LevelArenaWF ck6.en.t.u.levels := hu6.symm ▸ hwf1
  have hinst6 : InstOK ck6.en.t := hinst1.scope_grow hsk hxk
  have hlv6 : ArenaExtends ck.en.t.u.levels ck6.en.t.u.levels := hu6.symm ▸ hlvExt
  have hxk0 : TermArenasExtend ck.en.t.scope ck6.en.t.scope := hscope1 ▸ hxk
  have hcellOne6 : arenaCell ck6.en.t.u.levels one.val = some (.Succ 0#u32) := hu6.symm ▸ hcellOne1
  have hcellW6 : arenaCell ck6.en.t.u.levels w.val = some (.Max one u) := hu6.symm ▸ hcellW
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  unfold term.Terms.same_structure at hb2
  split at h
  · rename_i hb
    have hTE := same_true _ hok6.terms.store _ _ _ hb2 hb _ _ hT6 hE6
    obtain ⟨⟨r', ck7⟩, hinf, h⟩ := bind_eq_ok h
    refine ⟨one, w, ck6, hg6, hne6, hxk0, hlv6, hok6, hwf6, hinst6, hcellOne6, hcellW6, hT6, .inr ⟨hTE, r', ?_⟩⟩
    cases r' with
    | Ok l =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hinf, fun _ => ⟨l, rfl⟩⟩
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hinf, fun hr => by cases hr⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨one, w, ck6, hg6, hne6, hxk0, hlv6, hok6, hwf6, hinst6, hcellOne6, hcellW6, hT6, .inl ⟨rfl, _, rfl⟩⟩

/-- `check_quotient_type` (`quotient.rs:285-350`): on acceptance, the declared type is the canonical
quotient signature, and acceptance is the type's `infer_sort` succeeding on the checker that built it. -/
theorem check_quotient_type_sig {ck ck' : check.Checker} {d : env.Decl} {kind : Str}
    {quot mk eq u v : U32} {T : RawTerm}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hwf : LevelArenaWF ck.en.t.u.levels) (hinst : InstOK ck.en.t)
    (hty : RawTermDenotes (termCell ck.en.t.scope) d.ty T)
    (h : quotient.check_quotient_type ck d kind quot mk eq u v = Result.ok (.Ok (), ck')) :
    ∃ one w ck6 l,
      T = quotSigRaw kind quot mk eq u v w ∧
      Grown ck ck6 ∧ ck6.en.locals.val ≠ [] ∧ TermArenasExtend ck.en.t.scope ck6.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck6.en.t.u.levels ∧
      StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧ InstOK ck6.en.t ∧
      arenaCell ck6.en.t.u.levels one.val = some (.Succ 0#u32) ∧
      arenaCell ck6.en.t.u.levels w.val = some (.Max one u) ∧
      RawTermDenotes (termCell ck6.en.t.scope) d.ty T ∧
      check.Checker.infer_sort ck6 d.ty true = Result.ok (.Ok l, ck') := by
  obtain ⟨one, w, ck6, hg6, hne6, hxk, hlv, hok6, hwf6, hinst6, h1, hw, hT6, hc⟩ :=
    check_quotient_type_frame hok hwf hinst hty h
  rcases hc with ⟨-, e, he⟩ | ⟨hTE, r', hinf, hr⟩
  · cases he
  · obtain ⟨l, rfl⟩ := hr rfl
    exact ⟨one, w, ck6, l, hTE, hg6, hne6, hxk, hlv, hok6, hwf6, hinst6, h1, hw, hT6, hinf⟩



end Layered.Check
