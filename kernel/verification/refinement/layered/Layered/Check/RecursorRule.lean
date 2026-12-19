import Layered.Check.QuotientSteps
import Layered.Check.Iter

/-!
# Recursor Rules (`inductive::Recursors::rule`)

`Recursors::rule` builds the computation rule of one constructor: under binders for the parameters,
motives, minor premises and the constructor's fields, the minor premise applied to the fields and to
one induction hypothesis per recursive field. Each induction hypothesis abstracts the recursive
field's binders over the recursor applied to the parameters, motives, minor premises, the field's
indices and the field applied to its binders.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- A recursive field `(f, j, is, xs)` decoded over the node arena `N` with checker locals `locals`:
the recursor name it uses, the field, its indices, its binders and their locals. -/
def RecDecoded (self : inductive.Recursors) (N : scope_backend.Storage)
    (locals : alloc.vec.Vec (U32 × Option U32))
    (elem : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)
    (dec : U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm)) : Prop :=
  self.names.val[elem.2.1.val]? = some dec.1 ∧
    RawTermDenotes (termCell N) elem.1 dec.2.1 ∧
    List.Forall₂ (RawTermDenotes (termCell N)) elem.2.2.1.val dec.2.2.1 ∧
    List.Forall₂ (RawTermDenotes (termCell N)) elem.2.2.2.val dec.2.2.2.1 ∧
    List.Forall₂ (VarOK N locals) elem.2.2.2.val dec.2.2.2.2 ∧
    elem.2.2.2.val.length < 2 ^ 32

theorem RecDecoded.mono {self : inductive.Recursors} {a b : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} (hx : TermArenasExtend a b)
    {elem : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {dec : U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm)}
    (h : RecDecoded self a locals elem dec) : RecDecoded self b locals elem dec := by
  exact ⟨h.1, h.2.1.mono hx.cells, h.2.2.1.imp (fun _ _ hr => hr.mono hx.cells),
    h.2.2.2.1.imp (fun _ _ hr => hr.mono hx.cells), h.2.2.2.2.1.imp (fun _ _ hv => hv.mono hx), h.2.2.2.2.2⟩

/-- The decoded induction hypothesis of a recursive field: its binders closed over the recursor
applied to `pre` (parameters, motives, minor premises) and the field's indices, applied to the field
at its binders. -/
def ihRaw (us : List U32) (pre : List RawTerm)
    (dec : U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm)) : RawTerm :=
  bindRaw true dec.2.2.2.2
    (.app ((pre ++ dec.2.2.1).foldl .app (.const dec.1 us)) (dec.2.2.2.1.foldl .app dec.2.1))

/-- `Recursors::rule` loop (`inductive.rs:1697-1706`): one induction hypothesis per recursive field. -/
theorem rule_loop_ok (self : inductive.Recursors) (N0 : scope_backend.Storage)
    (locals : alloc.vec.Vec (U32 × Option U32)) (P M Mi : List RawTerm)
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi) :
    ∀ (iter : core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (ck : check.Checker) (ihs : alloc.vec.Vec U32) (res : check.Checker × alloc.vec.Vec U32),
      inductive.Recursors.rule_loop self iter ck ihs = Result.ok res →
      ∀ D, List.Forall₂ (RecDecoded self N0 locals) (sliceRest iter) D →
      StoreOK ck.en.t.u.levels ck.en.t.scope → TermArenasExtend N0 ck.en.t.scope → ck.en.locals = locals →
      res.1 = { ck with en := { ck.en with t := res.1.en.t } } ∧
        StoreOK res.1.en.t.u.levels res.1.en.t.scope ∧ TermArenasExtend ck.en.t.scope res.1.en.t.scope ∧
        res.1.en.t.u = ck.en.t.u ∧ res.2.val.take ihs.val.length = ihs.val ∧
        List.Forall₂ (RawTermDenotes (termCell res.1.en.t.scope)) (res.2.val.drop ihs.val.length)
          (D.map (ihRaw self.levels.val (P ++ M ++ Mi))) := by
  partial_induct inductive.Recursors.rule_loop
  intro loop ih iter ck ihs res h D hD hok hx0 hloc
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hs : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hs] at ho; cases ho
    rw [hnil] at hD
    cases hD
    exact ⟨rfl, hok, TermArenasExtend.refl _, rfl, by simp, by simp⟩
  | some elem =>
    obtain ⟨f, j, is, xs⟩ := elem
    have hcons : sliceRest iter = (f, j, is, xs) :: sliceRest iter1 := by
      rw [hrest]
      cases hs : sliceRest iter with
      | nil => rw [hs] at ho; cases ho
      | cons a l => rw [hs] at ho; cases ho; rfl
    rw [hcons] at hD
    obtain _ | ⟨hd, hD'⟩ := hD
    rename_i dec D'
    obtain ⟨n, F, Is, Xr, Xs⟩ := dec
    obtain ⟨hn, hF, hIs, hXr, hXs, hsmall⟩ := hd
    simp only at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    have hiv := Leap.Refinement.Levels.slice_index_val hi
    rw [hn] at hiv
    cases hiv
    have mono : ∀ {l : List U32} {rs : List RawTerm} {t : term.Terms},
        TermArenasExtend N0 t.scope → List.Forall₂ (RawTermDenotes (termCell N0)) l rs →
        List.Forall₂ (RawTermDenotes (termCell t.scope)) l rs :=
      fun hx hl => hl.imp (fun _ _ hr => hr.mono hx.cells)
    obtain ⟨⟨r, t1⟩, hc, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hok1, hx1, hu1, hr⟩ := constant_store_ok hok hc
    obtain ⟨⟨r1, t2⟩, h1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hok2, hx2, hu2, hr1⟩ := apps_store_ok hok1 hr (mono (hx0.trans hx1) hP) h1
    obtain ⟨⟨r2, t3⟩, h2, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hok3, hx3, hu3, hr2⟩ := apps_store_ok hok2 hr1 (mono ((hx0.trans hx1).trans hx2) hM) h2
    have hx03 := ((hx0.trans hx1).trans hx2).trans hx3
    obtain ⟨⟨r3, t4⟩, h3, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hok4, hx4, hu4, hr3⟩ := apps_store_ok hok3 hr2 (mono hx03 hMi) h3
    have hx04 := hx03.trans hx4
    obtain ⟨⟨r4, t5⟩, h4, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hok5, hx5, hu5, hr4⟩ := apps_store_ok hok4 hr3 (by simpa [alloc.vec.Vec.deref] using mono hx04 hIs) h4
    have hx05 := hx04.trans hx5
    obtain ⟨⟨fx, t6⟩, h5, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hok6, hx6, hu6, hfx⟩ := apps_store_ok hok5 (hF.mono hx05.cells) (by simpa [alloc.vec.Vec.deref] using mono hx05 hXr) h5
    have hx06 := hx05.trans hx6
    obtain ⟨⟨r5, t7⟩, h6, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hok7, hx7, hu7, hr5⟩ := app_store_ok hok6 (hr4.mono hx6.cells) hfx h6
    have hx07 := hx06.trans hx7
    obtain ⟨⟨i1, ck1⟩, hb, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨t8, rfl, hok8, hx8, hu8, hr6⟩ := checker_bind_ok (ck := { ck with en := { ck.en with t := t7 } })
      (vars := alloc.vec.Vec.deref xs) hok7
      (by simpa [alloc.vec.Vec.deref, hloc] using hXs.imp (fun _ _ hv => hv.mono hx07))
      (by simpa [alloc.vec.Vec.deref] using hsmall) hr5 hb
    obtain ⟨ihs1, hpush, h⟩ := bind_eq_ok h
    have hpv := Layered.Nbe.vec_push hpush
    obtain ⟨hres, hokr, hxr, hur, htake, hdrop⟩ :=
      ih _ _ _ _ h D' hD' hok8 (hx07.trans hx8) hloc
    have hx18 : TermArenasExtend ck.en.t.scope t8.scope := (hx1.trans (hx2.trans (hx3.trans (hx4.trans
      (hx5.trans (hx6.trans hx7)))))).trans hx8
    refine ⟨?_, hokr, hx18.trans hxr, ?_, ?_, ?_⟩
    · rw [hres]
    · rw [hur]
      change t8.u = ck.en.t.u
      rw [hu8, hu7, hu6, hu5, hu4, hu3, hu2, hu1]
    · rw [hpv] at htake
      have := congrArg (List.take ihs.val.length) htake
      simpa [List.take_take] using this
    · rw [hpv] at htake hdrop
      have hdecomp : res.2.val = ihs.val ++ ([i1] ++ res.2.val.drop (ihs.val ++ [i1]).length) := by
        conv_lhs => rw [← List.take_append_drop (ihs.val ++ [i1]).length res.2.val]
        rw [htake, List.append_assoc]
      have hsplit : res.2.val.drop ihs.val.length = i1 :: res.2.val.drop (ihs.val ++ [i1]).length := by
        conv_lhs => rw [hdecomp]
        rw [List.drop_left]
        rfl
      rw [hsplit]
      refine .cons ?_ hdrop
      have hpre : (P ++ M ++ Mi ++ Is) = (P ++ M ++ Mi) ++ Is := by simp
      have := hr6.mono hxr.cells
      simpa [ihRaw, List.foldl_append] using this

/-- The decoded right-hand side `Recursors::rule` builds for a constructor with fields `Fv`, minor
premise `m` and recursive fields `D`. -/
def ruleRaw (us : List U32) (Pv Mv Miv : List (U32 × RawTerm)) (P M Mi : List RawTerm)
    (Fv : List (U32 × RawTerm)) (Fr : List RawTerm) (m : RawTerm)
    (D : List (U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm))) : RawTerm :=
  bindRaw true Pv (bindRaw true Mv (bindRaw true Miv (bindRaw true Fv
    ((Fr ++ D.map (ihRaw us (P ++ M ++ Mi))).foldl .app m))))

/-- `Recursors::rule` (`inductive.rs:1688-1718`). -/
theorem rule_ok {self : inductive.Recursors} {ck ck' : check.Checker} {ctor minor : U32}
    {fields : Slice U32} {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {row : env.Rule} (N0 : scope_backend.Storage)
    {P M Mi Fr : List RawTerm} {Pv Mv Miv Fv : List (U32 × RawTerm)} {m : RawTerm}
    {D : List (U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm))}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 ck.en.locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 ck.en.locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 ck.en.locals) self.minors.val Miv)
    (hF : List.Forall₂ (RawTermDenotes (termCell N0)) fields.val Fr)
    (hFv : List.Forall₂ (VarOK N0 ck.en.locals) fields.val Fv)
    (hm : RawTermDenotes (termCell N0) minor m)
    (hD : List.Forall₂ (RecDecoded self N0 ck.en.locals) recursive.val D)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32 ∧ fields.val.length < 2 ^ 32)
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hx0 : TermArenasExtend N0 ck.en.t.scope)
    (h : inductive.Recursors.rule self ck ctor fields recursive minor = Result.ok (row, ck')) :
    row.ctor = ctor ∧ row.nfields = Slice.len fields ∧ ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ck'.en.t.u = ck.en.t.u ∧
      RawTermDenotes (termCell ck'.en.t.scope) row.rhs (ruleRaw self.levels.val Pv Mv Miv P M Mi Fv Fr m D) := by
  unfold inductive.Recursors.rule at h
  obtain ⟨iter, hit, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨⟨c, ihs⟩, hl, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hc, hokc, hxc, huc, -, hihs⟩ := rule_loop_ok self N0 ck.en.locals P M Mi hP hM hMi _ _ _ _ hl D
    (by simpa [sliceRest] using hD) hok hx0 rfl
  dsimp only at hc hokc hxc huc hihs
  have hnew : (alloc.vec.Vec.new U32).val.length = 0 := rfl
  rw [hnew, List.drop_zero] at hihs
  have hd : ∀ v : alloc.vec.Vec U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by
    simp [alloc.vec.Vec.deref]
  have hx0c := hx0.trans hxc
  have mono : ∀ {l : List U32} {rs : List RawTerm} {t : term.Terms},
      TermArenasExtend N0 t.scope → List.Forall₂ (RawTermDenotes (termCell N0)) l rs →
      List.Forall₂ (RawTermDenotes (termCell t.scope)) l rs :=
    fun hx hl => hl.imp (fun _ _ hr => hr.mono hx.cells)
  have hlocc : c.en.locals = ck.en.locals := by rw [hc]
  obtain ⟨⟨rhs, t⟩, h1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hok1, hx1, hu1, hr1⟩ := apps_store_ok hokc (hm.mono hx0c.cells) (mono hx0c hF) h1
  obtain ⟨⟨rhs1, t1⟩, h2, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hok2, hx2, hu2, hr2⟩ := apps_store_ok hok1 hr1
    (by rw [hd]; exact hihs.imp (fun _ _ hr => hr.mono hx1.cells)) h2
  have hx02 := (hx0c.trans hx1).trans hx2
  have hvars : ∀ {l : List U32} {vs : List (U32 × RawTerm)} {N : scope_backend.Storage},
      TermArenasExtend N0 N → List.Forall₂ (VarOK N0 ck.en.locals) l vs →
      List.Forall₂ (VarOK N ck.en.locals) l vs :=
    fun hx hl => hl.imp (fun _ _ hv => hv.mono hx)
  obtain ⟨⟨rhs2, ck1⟩, hb1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨t2, rfl, hok3, hx3, hu3, hr3⟩ := checker_bind_ok (ck := { c with en := { c.en with t := t1 } })
    hok2 (hlocc.symm ▸ hvars hx02 hFv) hsmall.2.2.2 hr2 hb1
  obtain ⟨⟨rhs3, ck2⟩, hb2, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨t3, rfl, hok4, hx4, hu4, hr4⟩ := checker_bind_ok (ck := { c with en := { c.en with t := t2 } })
    hok3 (hlocc.symm ▸ hvars (hx02.trans hx3) hMiv) hsmall.2.2.1 hr3 hb2
  obtain ⟨⟨rhs4, ck3⟩, hb3, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨t4, rfl, hok5, hx5, hu5, hr5⟩ := checker_bind_ok (ck := { c with en := { c.en with t := t3 } })
    hok4 (hlocc.symm ▸ hvars ((hx02.trans hx3).trans hx4) hMv) hsmall.2.1 hr4 hb3
  obtain ⟨⟨rhs5, ck4⟩, hb4, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨t5, rfl, hok6, hx6, hu6, hr6⟩ := checker_bind_ok (ck := { c with en := { c.en with t := t4 } })
    hok5 (hlocc.symm ▸ hvars (((hx02.trans hx3).trans hx4).trans hx5) hPv) hsmall.1 hr5 hb4
  cases Result.ok_injective h
  refine ⟨rfl, rfl, ?_, hok6, ?_, ?_, ?_⟩
  · rw [hc]
  · exact hxc.trans (hx1.trans (hx2.trans (hx3.trans (hx4.trans (hx5.trans hx6)))))
  · change t5.u = ck.en.t.u
    rw [hu6, hu5, hu4, hu3, hu2, hu1, huc]
  · simpa [ruleRaw, List.foldl_append] using hr6


end Layered.Check
