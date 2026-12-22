import Layered.Check.MinorPremise
import Layered.Check.RecursorRule
import SessionTheory.ListLemmas

/-!
# Recursor Declarations (`inductive.rs`: `Recursors::rules`, `Recursors::declarations`)

Each family's recursor type binds the parameters, motives, minor premises, indices and major premise
over the motive applied to the indices and the major premise. Its computation rules are those of the
constructors of the family, in order, the `k`-th using the minor premise after the minor premises of
the earlier families' constructors.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A recursive field decoded for `Recursors::rule`. -/
abbrev RecDec := U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm)

/-- A constructor's fields and recursive fields, as `minor_premises` returns them. -/
abbrev CtorArgsT := alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)

theorem RecDecoded.of_names {self self' : inductive.Recursors} {N : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {elem : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {dec : RecDec} (hn : self'.names = self.names) (h : RecDecoded self N locals elem dec) :
    RecDecoded self' N locals elem dec := by
  unfold RecDecoded at *
  rw [hn]
  exact h

/-- A constructor's arguments decoded for `Recursors::rule`: its fields' readings and locals, and its
recursive fields. -/
def RuleIn (self : inductive.Recursors) (N : scope_backend.Storage)
    (locals : alloc.vec.Vec (U32 × Option U32)) (x : inductive.Ctor × CtorArgsT)
    (y : inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) : Prop :=
  y.1 = x.1 ∧ List.Forall₂ (RawTermDenotes (termCell N)) x.2.1.val y.2.1 ∧
    List.Forall₂ (VarOK N locals) x.2.1.val y.2.2.1 ∧ x.2.1.val.length < 2 ^ 32 ∧
    List.Forall₂ (RecDecoded self N locals) x.2.2.val y.2.2.2

theorem RuleIn.mono {self : inductive.Recursors} {a b : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {x : inductive.Ctor × CtorArgsT}
    {y : inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec} (h : RuleIn self a locals x y)
    (hx : TermArenasExtend a b) : RuleIn self b locals x y :=
  ⟨h.1, h.2.1.imp fun _ _ hr => hr.mono hx.cells, h.2.2.1.imp fun _ _ hv => hv.mono hx, h.2.2.2.1,
    h.2.2.2.2.imp fun _ _ hd => hd.mono hx⟩
/-- The computation rule `row` built for the decoded constructor `yk.1` with the minor premise at
position `yk.2`. -/
def RuleOut (us : List U32) (N : scope_backend.Storage)
    (Pv Mv Miv : List (U32 × RawTerm)) (P M Mi : List RawTerm) (row : env.Rule)
    (yk : (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) × Nat) : Prop :=
  row.ctor = yk.1.1.d.name ∧ row.nfields.val = yk.1.2.1.length ∧
    ∃ m, Mi[yk.2]? = some m ∧
      RawTermDenotes (termCell N) row.rhs (ruleRaw us Pv Mv Miv P M Mi yk.1.2.2.1 yk.1.2.1 m yk.1.2.2.2)

theorem RuleOut.mono {us : List U32} {a b : scope_backend.Storage}
    {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm} {row : env.Rule}
    {yk : (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) × Nat}
    (h : RuleOut us a Pv Mv Miv P M Mi row yk) (hx : TermArenasExtend a b) : RuleOut us b Pv Mv Miv P M Mi row yk := by
  obtain ⟨h1, h2, m, hm, hr⟩ := h
  exact ⟨h1, h2, m, hm, hr.mono hx.cells⟩
theorem checker_bind_scopeOnly {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) : ScopeOnly ck.en.t ck'.en.t := by
  obtain ⟨t', rfl, hs⟩ := checker_bind_scope h
  exact hs

theorem app_scope {t t' : term.Terms} {f a i : U32} (h : term.Terms.app t f a = Result.ok (i, t')) : ScopeOnly t t' := by
  unfold term.Terms.app at h
  exact terms_node_scopeOnly h

/-- `Recursors::rule`'s loop writes only the checker's term scope. -/
theorem rule_loop_scope (self : inductive.Recursors) :
    ∀ (iter : core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (ck : check.Checker) (ihs : alloc.vec.Vec U32) (res : check.Checker × alloc.vec.Vec U32),
      inductive.Recursors.rule_loop self iter ck ihs = Result.ok res → ScopeOnly ck.en.t res.1.en.t := by
  partial_induct inductive.Recursors.rule_loop
  intro loop ih iter ck ihs res h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    exact ScopeOnly.refl _
  | some e =>
    obtain ⟨f, j, is, xs⟩ := e
    simp only at h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, t1⟩, h1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r1, t2⟩, h2, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r2, t3⟩, h3, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r3, t4⟩, h4, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r4, t5⟩, h5, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨fx, t6⟩, h6, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r5, t7⟩, h7, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨i1, ck1⟩, h8, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨ihs1, -, h⟩ := bind_eq_ok h
    have hs7 : ScopeOnly ck.en.t t7 :=
      ((((((constant_scope h1).trans (apps_scope h2)).trans (apps_scope h3)).trans (apps_scope h4)).trans
        (apps_scope h5)).trans (apps_scope h6)).trans (app_scope h7)
    exact (hs7.trans (checker_bind_scopeOnly h8)).trans (ih iter1 ck1 ihs1 res h)

/-- `Recursors::rule` writes only the checker's term scope. -/
theorem rule_scope {self : inductive.Recursors} {ck ck' : check.Checker} {ctor minor : U32} {fields : Slice U32}
    {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)} {row : env.Rule}
    (h : inductive.Recursors.rule self ck ctor fields recursive minor = Result.ok (row, ck')) : ScopeOnly ck.en.t ck'.en.t := by
  unfold inductive.Recursors.rule at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨c, ihs⟩, hl, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs, t⟩, h1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs1, t1⟩, h2, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs2, ck1⟩, h3, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs3, ck2⟩, h4, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs4, ck3⟩, h5, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs5, ck4⟩, h6, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  exact (((((rule_loop_scope self _ ck _ _ hl).trans (apps_scope h1)).trans (apps_scope h2)).trans
    (checker_bind_scopeOnly h3)).trans ((checker_bind_scopeOnly h4).trans
      ((checker_bind_scopeOnly h5).trans (checker_bind_scopeOnly h6))))

/-- `Recursors::rules` loop (`inductive.rs:2068-2074`): the constructors of `induct`, in order, get
their computation rules, the `k`-th with the minor premise at `first` plus the rules before it. -/
theorem rules_loop_ok (self : inductive.Recursors) (b b1 : Bool) (induct : U32) (first : Usize)
    (N0 : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32) :
    ∀ iter ck rules out, inductive.Recursors.rules_loop self iter b b1 ck induct first rules = Result.ok out →
      ∀ Rs, List.Forall₂ (RuleIn self N0 locals) ((sliceRest iter.fst).zip (sliceRest iter.snd)) Rs →
      StoreOK ck.en.t.u.levels ck.en.t.scope → TermArenasExtend N0 ck.en.t.scope → ck.en.locals = locals →
      first.val + rules.val.length ≤ self.minors.val.length →
      ∃ new, out.1.val = rules.val ++ new ∧ out.2 = { ck with en := { ck.en with t := out.2.en.t } } ∧
        StoreOK out.2.en.t.u.levels out.2.en.t.scope ∧ TermArenasExtend ck.en.t.scope out.2.en.t.scope ∧
        ScopeOnly ck.en.t out.2.en.t ∧
        first.val + out.1.val.length ≤ self.minors.val.length ∧
        List.Forall₂ (RuleOut self.levels.val out.2.en.t.scope Pv Mv Miv P M Mi) new
          ((Rs.filter fun y => decide (y.1.induct = induct)).zipIdx (first.val + rules.val.length)) := by
  partial_induct inductive.Recursors.rules_loop
  intro loop ih iter ck rules out h Rs hR hok hx0 hloc hbound
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨c, a, rfl, hfst, hsnd⟩
  · simp only at h
    cases Result.ok_injective h
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz] at hR
    cases hR
    exact ⟨[], by simp, rfl, hok, TermArenasExtend.refl _, ScopeOnly.refl _, hbound, by simp⟩
  · rw [hfst, hsnd, List.zip_cons_cons] at hR
    obtain ⟨y, Rs', rfl, hy, hR'⟩ : ∃ y Rs', Rs = y :: Rs' ∧ RuleIn self N0 locals (c, a) y ∧
        List.Forall₂ (RuleIn self N0 locals) ((sliceRest iter1.fst).zip (sliceRest iter1.snd)) Rs' := by
      cases hR with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    obtain ⟨fields, recursive⟩ := a
    obtain ⟨hyc, hFr, hFv, hFs, hD⟩ := hy
    change (if (c.induct != induct) = true then _ else _) = _ at h
    split at h
    · rename_i hne
      have hne' : c.induct ≠ induct := by simpa using hne
      obtain ⟨new, hnew, hck, hok', hx', hu', hbound', hall⟩ := ih iter1 ck rules out h Rs' hR' hok hx0 hloc hbound
      refine ⟨new, hnew, hck, hok', hx', hu', hbound', ?_⟩
      have : (y :: Rs').filter (fun y => decide (y.1.induct = induct)) = Rs'.filter fun y => decide (y.1.induct = induct) := by
        rw [List.filter_cons_of_neg]; rw [hyc]; simpa using hne'
      rw [this]
      exact hall
    · rename_i heq
      have heq' : c.induct = induct := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using heq
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1v : i1.val = first.val + rules.val.length := by
        rw [← Result.ok_injective hi1]
        exact Leap.Refinement.Models.usize_wrapping_add_val first (alloc.vec.Vec.len rules)
          (hbound.trans self.minors.property)
      obtain ⟨minor, hmin, h⟩ := bind_eq_ok h
      have hminv := Layered.Nbe.slice_index_usize_eq hmin
      obtain ⟨m, hmi, hrm⟩ := List.Forall₂.getElem?_left hMi hminv
      obtain ⟨⟨r, ck1⟩, hrule, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨rules1, hr1, h⟩ := bind_eq_ok h
      subst hloc
      have hD' : List.Forall₂ (RecDecoded { self with k := b, has_large_elim := b1 } N0 ck.en.locals) (alloc.vec.Vec.deref recursive).val
          y.2.2.2 := by
        simpa [alloc.vec.Vec.deref] using hD.imp fun _ _ hd => RecDecoded.of_names (self' := { self with k := b, has_large_elim := b1 }) rfl hd
      obtain ⟨hctor, hnf, hck1, hok1, hx1, hu1, hrhs⟩ :=
        rule_ok (self := { self with k := b, has_large_elim := b1 }) N0 hP hM hMi hPv hMv hMiv (by simpa [alloc.vec.Vec.deref] using hFr)
          (by simpa [alloc.vec.Vec.deref] using hFv) hrm hD'
          ⟨hsmall.1, hsmall.2.1, hsmall.2.2, by simpa [alloc.vec.Vec.deref] using hFs⟩ hok hx0 hrule
      have hloc1 : ck1.en.locals = ck.en.locals := by rw [hck1]
      have hr1v := Layered.Nbe.vec_push hr1
      have hnext : first.val + rules1.val.length ≤ self.minors.val.length := by
        have hlt := (List.getElem?_eq_some_iff.mp hminv).1
        rw [hr1v, List.length_append, List.length_singleton]
        omega
      obtain ⟨new, hnew, hck', hok', hx', hu', hbound', hall⟩ :=
        ih iter1 ck1 rules1 out h Rs' hR' hok1 (hx0.trans hx1) hloc1 hnext
      refine ⟨r :: new, by rw [hnew, hr1v]; simp, by rw [hck', hck1], hok', hx1.trans hx',
        (rule_scope hrule).trans hu', hbound', ?_⟩
      have hf : (y :: Rs').filter (fun y => decide (y.1.induct = induct)) =
          y :: Rs'.filter fun y => decide (y.1.induct = induct) := by
        rw [List.filter_cons_of_pos]; rw [hyc]; simpa using heq'
      rw [hf, List.zipIdx_cons]
      rw [hr1v] at hall
      simp only [List.length_append, List.length_singleton] at hall
      refine .cons ⟨by rw [hctor, hyc], ?_, m, by rw [← hi1v]; exact hmi, hrhs.mono hx'.cells⟩ (by simpa [Nat.add_assoc] using hall)
      rw [hnf]
      simp [Slice.len, alloc.vec.Vec.deref, hFr.length_eq]

/-- `Recursors::rules` (`inductive.rs:1670-1687`). -/
theorem rules_ok {self : inductive.Recursors} {ck ck' : check.Checker} {induct : U32}
    {ctors : Slice inductive.Ctor} {ctor_args : Slice CtorArgsT} {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (N0 : scope_backend.Storage) {locals : alloc.vec.Vec (U32 × Option U32)}
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32)
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    (hR : List.Forall₂ (RuleIn self N0 locals) (ctors.val.zip ctor_args.val) Rs)
    (hloc : ck.en.locals = locals) (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hx0 : TermArenasExtend N0 ck.en.t.scope)
    (hfirst : first.val ≤ self.minors.val.length)
    (h : inductive.Recursors.rules self ck induct ctors ctor_args first = Result.ok (rules, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧ ScopeOnly ck.en.t ck'.en.t ∧
      first.val + rules.val.length ≤ self.minors.val.length ∧
      List.Forall₂ (RuleOut self.levels.val ck'.en.t.scope Pv Mv Miv P M Mi) rules.val
        ((Rs.filter fun y => decide (y.1.induct = induct)).zipIdx first.val) := by
  unfold inductive.Recursors.rules at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, hnew, hck, hok', hx', hu', hbound, hall⟩ :=
    rules_loop_ok self self.k self.has_large_elim induct first N0 locals hP hM hMi hPv hMv hMiv hsmall _ ck _ _ h Rs
      (by simpa [sliceRest] using hR) hok hx0 hloc (by simpa [alloc.vec.Vec.new] using hfirst)
  simp [alloc.vec.Vec.new] at hnew
  refine ⟨hck, hok', hx', hu', hbound, ?_⟩
  rw [hnew]
  simpa [alloc.vec.Vec.new] using hall

/-- A family's info decoded: its index locals, its major premise local and its motive local. -/
def InfoIn (N : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (info : inductive.Info) (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) : Prop :=
  List.Forall₂ (VarOK N locals) info.indices.val iq.1 ∧ info.indices.val.length < 2 ^ 32 ∧
    VarOK N locals info.major iq.2.1 ∧ VarOK N locals info.motive iq.2.2

/-- The raw type of a recursor: the parameters, motives, minor premises, indices and major premise
bound over the motive applied to the indices and the major premise. -/
def recTyRaw (Pv Mv Miv : List (U32 × RawTerm)) (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) :
    RawTerm :=
  bindRaw false Pv (bindRaw false Mv (bindRaw false Miv (bindRaw false iq.1 (bindRaw false ([iq.2.1])
    (.app ((iq.1.map fun q => RawTerm.free q.1).foldl .app (.free iq.2.2.1)) (.free iq.2.1.1))))))

/-- The number of constructors of the families before position `k`: the position of the first minor
premise of family `k`. -/
def prevCtorCount (inds : List inductive.Ind)
    (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)) (k : Nat) : Nat :=
  ((inds.take k).map fun ind => (Rs.filter fun y => decide (y.1.induct = ind.d.name)).length).sum

theorem prevCtorCount_succ {inds : List inductive.Ind}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)} {k : Nat} {x : inductive.Ind}
    (hx : inds[k]? = some x) :
    prevCtorCount inds Rs (k + 1) = prevCtorCount inds Rs k + (Rs.filter fun y => decide (y.1.induct = x.d.name)).length := by
  unfold prevCtorCount
  rw [List.take_add_one, hx]
  simp [List.map_append, List.sum_append]

/-- A generated recursor declaration `d` of the family `ik.1` at position `ik.2` of the block `inds`. -/
def DeclOut (self : inductive.Recursors) (inds : List inductive.Ind) (N : scope_backend.Storage)
    (Pv Mv Miv : List (U32 × RawTerm))
    (P M Mi : List RawTerm) (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) (np nInds : Usize)
    (k has_large_elim : Bool) (d : env.Decl) (ik : inductive.Ind × Nat) : Prop :=
  ∃ iq, Is[ik.2]? = some iq ∧ self.names.val[ik.2]? = some d.name ∧ d.params.val = self.universes.val ∧
    d.unsafe_ = ik.1.d.unsafe_ ∧ d.«partial» = false ∧ RawTermDenotes (termCell N) d.ty (recTyRaw Pv Mv Miv iq) ∧
    ∃ rules : alloc.vec.Vec env.Rule,
      d.kind = .Recursor np ik.1.indices nInds (Slice.len self.minors) rules k ik.1.d.name ∧
      List.Forall₂ (RuleOut self.levels.val N Pv Mv Miv P M Mi) rules.val
        (if has_large_elim then (Rs.filter fun y => decide (y.1.induct = ik.1.d.name)).zipIdx (prevCtorCount inds Rs ik.2) else [])

theorem DeclOut.mono {self : inductive.Recursors} {inds : List inductive.Ind} {a b : scope_backend.Storage}
    {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {np nInds : Usize}
    {k has_large_elim : Bool} {d : env.Decl} {ik : inductive.Ind × Nat}
    (h : DeclOut self inds a Pv Mv Miv P M Mi Rs Is np nInds k has_large_elim d ik)
    (hx : TermArenasExtend a b) : DeclOut self inds b Pv Mv Miv P M Mi Rs Is np nInds k has_large_elim d ik := by
  obtain ⟨iq, h1, h2, h3, h4, h5, h6, rules, h7, h8⟩ := h
  exact ⟨iq, h1, h2, h3, h4, h5, h6.mono hx.cells, rules, h7, h8.imp fun _ _ hr => hr.mono hx⟩
private theorem bind_recursor_step_ok
    {N0 : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {ck ck' : check.Checker} {vars : Slice U32} {body out : U32}
    {xs : List (U32 × RawTerm)} {raw : RawTerm}
    (store : StoreOK ck.en.t.u.levels ck.en.t.scope) (inputExt : TermArenasExtend N0 ck.en.t.scope)
    (sameLocals : ck.en.locals = locals) (varsOK : List.Forall₂ (VarOK N0 locals) vars.val xs)
    (small : vars.val.length < 2 ^ 32) (reads : RawTermDenotes (termCell ck.en.t.scope) body raw)
    (run : ck.bind vars body false = .ok (out, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ScopeOnly ck.en.t ck'.en.t ∧ RawTermDenotes (termCell ck'.en.t.scope) out (bindRaw false xs raw) := by
  have bound : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) vars.val xs := by
    rw [sameLocals]
    exact varsOK.imp fun _ _ h => h.mono inputExt
  obtain ⟨_, rfl, store', grows, _, reads'⟩ := checker_bind_ok store bound small reads run
  exact ⟨rfl, store', grows, checker_bind_scopeOnly run, reads'⟩

private theorem bind_recursor_type_ok
    {self : inductive.Recursors} {info : inductive.Info}
    {N0 : scope_backend.Storage} {ck ck₁ ck₂ ck₃ ck₄ ck₅ : check.Checker} {major : Slice U32}
    {ret ty ty₁ ty₂ ty₃ ty₄ : U32}
    {Pv Mv Miv : List (U32 × RawTerm)}
    {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)}
    (store : StoreOK ck.en.t.u.levels ck.en.t.scope) (inputExt : TermArenasExtend N0 ck.en.t.scope)
    (indices : List.Forall₂ (VarOK N0 ck.en.locals) info.indices.val iq.1)
    (indicesSmall : info.indices.val.length < 2 ^ 32)
    (majorOK : VarOK N0 ck.en.locals info.major iq.2.1) (majorSlice : major.val = [info.major])
    (params : List.Forall₂ (VarOK N0 ck.en.locals) self.params.val Pv)
    (motives : List.Forall₂ (VarOK N0 ck.en.locals) self.motives.val Mv)
    (minors : List.Forall₂ (VarOK N0 ck.en.locals) self.minors.val Miv)
    (small : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32)
    (body : RawTermDenotes (termCell ck.en.t.scope) ret
      (.app ((iq.1.map fun q => RawTerm.free q.1).foldl .app (.free iq.2.2.1)) (.free iq.2.1.1)))
    (bindMajor : ck.bind major ret false = .ok (ty, ck₁))
    (bindIndices : ck₁.bind (alloc.vec.Vec.deref info.indices) ty false = .ok (ty₁, ck₂))
    (bindMinors : ck₂.bind self.minors ty₁ false = .ok (ty₂, ck₃))
    (bindMotives : ck₃.bind self.motives ty₂ false = .ok (ty₃, ck₄))
    (bindParams : ck₄.bind self.params ty₃ false = .ok (ty₄, ck₅)) :
    ck₅ = { ck with en := { ck.en with t := ck₅.en.t } } ∧
      StoreOK ck₅.en.t.u.levels ck₅.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck₅.en.t.scope ∧
      ScopeOnly ck.en.t ck₅.en.t ∧ RawTermDenotes (termCell ck₅.en.t.scope) ty₄ (recTyRaw Pv Mv Miv iq) := by
  obtain ⟨majorFrame, store₁, ext₁, scope₁, body₁⟩ :=
    bind_recursor_step_ok store inputExt rfl (xs := [iq.2.1])
      (by rw [majorSlice]; exact .cons majorOK .nil) (by rw [majorSlice]; simp) body bindMajor
  have ext₀₁ := inputExt.trans ext₁
  have locals₁ : ck₁.en.locals = ck.en.locals := by rw [majorFrame]
  obtain ⟨indexFrame, store₂, ext₂, scope₂, body₂⟩ :=
    bind_recursor_step_ok store₁ ext₀₁ locals₁ (xs := iq.1)
      (by simpa [alloc.vec.Vec.deref] using indices)
      (by simpa [alloc.vec.Vec.deref] using indicesSmall) body₁ bindIndices
  have ext₀₂ := ext₀₁.trans ext₂
  have locals₂ : ck₂.en.locals = ck.en.locals := by rw [indexFrame, locals₁]
  obtain ⟨minorFrame, store₃, ext₃, scope₃, body₃⟩ :=
    bind_recursor_step_ok store₂ ext₀₂ locals₂ minors small.2.2 body₂ bindMinors
  have ext₀₃ := ext₀₂.trans ext₃
  have locals₃ : ck₃.en.locals = ck.en.locals := by rw [minorFrame, locals₂]
  obtain ⟨motiveFrame, store₄, ext₄, scope₄, body₄⟩ :=
    bind_recursor_step_ok store₃ ext₀₃ locals₃ motives small.2.1 body₃ bindMotives
  have ext₀₄ := ext₀₃.trans ext₄
  have locals₄ : ck₄.en.locals = ck.en.locals := by rw [motiveFrame, locals₃]
  obtain ⟨paramFrame, store₅, ext₅, scope₅, body₅⟩ :=
    bind_recursor_step_ok store₄ ext₀₄ locals₄ params small.1 body₄ bindParams
  have frame := paramFrame.trans (by rw [motiveFrame, minorFrame, indexFrame, majorFrame])
  exact ⟨frame, store₅, (((ext₁.trans ext₂).trans ext₃).trans ext₄).trans ext₅,
    (((scope₁.trans scope₂).trans scope₃).trans scope₄).trans scope₅, body₅⟩

/-- `Recursors::declarations` loop (`inductive.rs:2021-2054`): each remaining family gets its recursor
declaration. -/
theorem declarations_loop_ok (self : inductive.Recursors) (inds : Slice inductive.Ind) (infos : Slice inductive.Info)
    (ctors : Slice inductive.Ctor) (ctor_args : Slice CtorArgsT) (b b1 : Bool)
    (N0 : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32)
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))}
    (hI : List.Forall₂ (InfoIn N0 locals) infos.val Is)
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    (hR : List.Forall₂ (RuleIn self N0 locals) (ctors.val.zip ctor_args.val) Rs)
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0) :
    ∀ iter ck generated minor_idx out,
      inductive.Recursors.declarations_loop self inds infos ctors ctor_args iter b b1 ck generated minor_idx = Result.ok out →
      StoreOK ck.en.t.u.levels ck.en.t.scope → TermArenasExtend N0 ck.en.t.scope → ck.en.locals = locals →
      iter.iter.slice = inds → iter.iter.i = iter.count.val →
      (b1 = true → minor_idx.val = prevCtorCount inds.val Rs iter.count.val) → minor_idx.val ≤ self.minors.val.length →
      ∃ new, out.1.val = generated.val ++ new ∧ out.2 = { ck with en := { ck.en with t := out.2.en.t } } ∧
        StoreOK out.2.en.t.u.levels out.2.en.t.scope ∧ TermArenasExtend ck.en.t.scope out.2.en.t.scope ∧
        ScopeOnly ck.en.t out.2.en.t ∧
        List.Forall₂ (DeclOut self inds.val out.2.en.t.scope Pv Mv Miv P M Mi Rs Is i0.params (Slice.len inds) b b1) new
          ((sliceRest iter.iter).zipIdx iter.count.val) := by
  partial_induct inductive.Recursors.declarations_loop
  intro loop ih iter ck generated minor_idx out h hok hx0 hloc hsl0 hi0' hmidx hbound
  subst hloc
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases enumerate_next_cases hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi, hc⟩
  · simp only at h
    cases Result.ok_injective h
    have : sliceRest iter.iter = [] := by simp [sliceRest]; omega
    rw [this]
    exact ⟨[], by simp, rfl, hok, TermArenasExtend.refl _, ScopeOnly.refl _, by simp⟩
  · have hrest : sliceRest iter.iter = iter.iter.slice.val[iter.iter.i] :: sliceRest iter1.iter := by
      simp only [sliceRest, hsl, hi]
      exact List.drop_eq_getElem_cons hlt
    set x := iter.iter.slice.val[iter.iter.i]
    dsimp only at h
    obtain ⟨info, hinfo, h⟩ := bind_eq_ok h
    obtain ⟨iq, hiq, hiI⟩ := List.Forall₂.getElem?_left hI (Layered.Nbe.slice_index_usize_eq hinfo)
    obtain ⟨hidx, hilen, hmaj, hmot⟩ := hiI
    obtain ⟨⟨ret, t⟩, hret, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨-, -, hcm, -, -⟩ := hmot
    obtain ⟨hokR, hxR, huR, hrR⟩ := apps_store_ok hok ((RawTermDenotes.free hcm).mono hx0.cells)
      (by rw [show (alloc.vec.Vec.deref info.indices).val = info.indices.val by simp [alloc.vec.Vec.deref]]
          exact (varOK_args hidx).imp fun _ _ h => h.mono hx0.cells) hret
    obtain ⟨⟨ret1, t1⟩, hret1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hmaj' := hmaj
    obtain ⟨-, -, hcj, -, -⟩ := hmaj'
    obtain ⟨hok1, hx1, hu1, hr1⟩ := app_store_ok hokR hrR ((RawTermDenotes.free hcj).mono (hx0.trans hxR).cells) hret1
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1v : s1.val = [info.major] := by
      simp only [lift] at hs1
      cases Result.ok_injective hs1
      rfl
    have hx01 := (hx0.trans hxR).trans hx1
    obtain ⟨⟨ty, ck1⟩, hb1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨ty1, ck2⟩, hb2, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨ty2, ck3⟩, hb3, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨ty3, ck4⟩, hb4, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨ty4, ck5⟩, hb5, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    let binderStart := { ck with en := { ck.en with t := t1 } }
    obtain ⟨hck5, hokB5, hxB5, huB5, hrB5⟩ :=
      bind_recursor_type_ok (ck := binderStart) hok1 hx01 hidx hilen hmaj hs1v hPv hMv hMiv hsmall hr1
        hb1 hb2 hb3 hb4 hb5
    have hx06 := hx01.trans hxB5
    obtain ⟨⟨ck6, mi1, rules⟩, hbranch, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hxk : inds.val[iter.count.val]? = some iter.iter.slice.val[iter.iter.i] := by
      rw [← hi0', ← hsl0]; exact List.getElem?_eq_getElem hlt
    have hstep : ck6 = { ck5 with en := { ck5.en with t := ck6.en.t } } ∧
        StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ TermArenasExtend ck5.en.t.scope ck6.en.t.scope ∧
        ScopeOnly ck5.en.t ck6.en.t ∧
        (b1 = true → mi1.val = prevCtorCount inds.val Rs (iter.count.val + 1)) ∧
        mi1.val ≤ self.minors.val.length ∧
        List.Forall₂ (RuleOut self.levels.val ck6.en.t.scope Pv Mv Miv P M Mi) rules.val
          (if b1 then (Rs.filter fun y => decide (y.1.induct = iter.iter.slice.val[iter.iter.i].d.name)).zipIdx (prevCtorCount inds.val Rs iter.count.val) else []) := by
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hbranch ⊢
        obtain ⟨⟨rs, ck6'⟩, hrules, hbranch⟩ := bind_eq_ok hbranch
        simp only [Aeneas.Std.uncurry_apply_pair] at hbranch
        obtain ⟨mi2, hmi2, hbranch⟩ := bind_eq_ok hbranch
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbranch)
        obtain ⟨hck6, hok6, hx6, hu6, hnext, hrulesR⟩ :=
          rules_ok (self := { self with k := b, has_large_elim := true }) N0 hP hM hMi hPv hMv hMiv hsmall
            (hR.imp fun _ _ hr => ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
              hr.2.2.2.2.imp fun _ _ hd => RecDecoded.of_names (self' := { self with k := b, has_large_elim := true }) rfl hd⟩)
            (by rw [hck5]) hokB5 hx06 hbound hrules
        have hmi1v : mi1.val = minor_idx.val + rs.val.length := by
          rw [← Result.ok_injective hmi2]
          exact Leap.Refinement.Models.usize_wrapping_add_val minor_idx (alloc.vec.Vec.len rs)
            (hnext.trans self.minors.property)
        have hrl : rs.val.length = (Rs.filter fun y => decide (y.1.induct = iter.iter.slice.val[iter.iter.i].d.name)).length := by
          rw [hrulesR.length_eq, List.length_zipIdx]
        refine ⟨hck6, hok6, hx6, hu6, fun _ => by rw [hmi1v, hmidx rfl, hrl, prevCtorCount_succ hxk],
          hmi1v.symm ▸ hnext, by rw [← hmidx rfl]; exact hrulesR⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbranch ⊢
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbranch)
        exact ⟨rfl, hokB5, TermArenasExtend.refl _, ScopeOnly.refl _, fun h => by cases h, hbound,
          by simp [alloc.vec.Vec.new]⟩
    obtain ⟨hck6, hok6, hx6, hu6, hmiNext, hnext, hrulesR⟩ := hstep
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨gen1, hg1, h⟩ := bind_eq_ok h
    have hi3' : i3 = i0 := by
      have := Layered.Nbe.slice_index_usize_eq hi3
      rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
      exact (Option.some.inj this).symm
    subst hi3'
    have hvv : v.val = self.universes.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 self.universes (fun _ _ => rfl)
      rw [hv, WP.spec_ok] at hsp
      exact (congrArg Slice.val hsp).symm
    have hi2v := Layered.Nbe.slice_index_usize_eq hi2
    obtain ⟨new, hnew, hck', hok', hx', hu', hall⟩ := ih iter1 ck6 gen1 mi1 out h hok6 (hx06.trans hx6)
      (by rw [hck6, hck5]) (by rw [hsl, hsl0]) (by rw [hi, hc, hi0']) (by rw [hc]; exact hmiNext) hnext
    refine ⟨_ :: new, by rw [hnew, Layered.Nbe.vec_push hg1, List.append_assoc]; rfl, by rw [hck', hck6, hck5], hok',
      ((((hxR.trans hx1).trans hxB5).trans hx6).trans hx'),
      ((((apps_scope hret).trans (app_scope hret1)).trans huB5).trans hu6).trans hu', ?_⟩
    rw [hrest, List.zipIdx_cons, ← hc]
    refine .cons ⟨iq, hiq, hi2v, hvv, rfl, rfl, ?_, rules, rfl,
      hrulesR.imp fun _ _ hr => hr.mono hx'⟩ hall
    exact (by simpa [recTyRaw] using hrB5.mono (hx6.trans hx').cells)


/-- `Recursors::declarations` (`inductive.rs:2011-2056`): every family of the block gets its recursor
declaration, in order. -/
theorem declarations_ok {self : inductive.Recursors} {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor} {ctor_args : Slice CtorArgsT}
    {decls : alloc.vec.Vec env.Decl} (N0 : scope_backend.Storage)
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 ck.en.locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 ck.en.locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 ck.en.locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32)
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))}
    (hI : List.Forall₂ (InfoIn N0 ck.en.locals) infos.val Is)
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    (hR : List.Forall₂ (RuleIn self N0 ck.en.locals) (ctors.val.zip ctor_args.val) Rs)
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0)
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hx0 : TermArenasExtend N0 ck.en.t.scope)
    (h : inductive.Recursors.declarations self ck inds infos ctors ctor_args = Result.ok (decls, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧ ScopeOnly ck.en.t ck'.en.t ∧
      List.Forall₂ (DeclOut self inds.val ck'.en.t.scope Pv Mv Miv P M Mi Rs Is i0.params (Slice.len inds) self.k self.has_large_elim)
        decls.val (inds.val.zipIdx 0) := by
  unfold inductive.Recursors.declarations at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, hnew, hck, hok', hx', hu', hall⟩ :=
    declarations_loop_ok self inds infos ctors ctor_args self.k self.has_large_elim N0 ck.en.locals hP hM hMi hPv hMv hMiv hsmall hI hR
      hi0 _ ck _ _ _ h hok hx0 rfl rfl rfl (fun _ => by simp [prevCtorCount]) (Nat.zero_le _)
  simp [alloc.vec.Vec.new] at hnew
  refine ⟨hck, hok', hx', hu', ?_⟩
  rw [hnew]
  simpa [sliceRest] using hall


end Layered.Check
