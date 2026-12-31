import Layered.Check.ValidateAll

/-!
# What `builtins::validate` accepts under a reserved name

A declaration whose name text is reserved passes `builtins::validate` only with the reserved kind
(`builtins.rs:88-120`): a reserved constructor name is a constructor, and a reserved inductive name is a
single-member family whose constructors carry the reserved names in order.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (arenaCell)

namespace Layered.Check

theorem reserved_shape_nat :
    builtins.reserved_shape (toStr "Nat") = Result.ok (some (0#usize, .Inductive 0#usize 0#usize .Nat)) := by
  unfold builtins.reserved_shape
  simp (disch := (rw [U32.max_eq]; decide)) [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, toStr_eq_iff]

theorem reserved_shape_natZero :
    builtins.reserved_shape (toStr "Nat.zero") = Result.ok (some (0#usize, .Constructor (toStr "Nat") 0#usize 0#usize)) := by
  unfold builtins.reserved_shape
  simp (disch := (rw [U32.max_eq]; decide)) [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, toStr_eq_iff]

theorem reserved_shape_natSucc :
    builtins.reserved_shape (toStr "Nat.succ") = Result.ok (some (0#usize, .Constructor (toStr "Nat") 0#usize 1#usize)) := by
  unfold builtins.reserved_shape
  simp (disch := (rw [U32.max_eq]; decide)) [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, toStr_eq_iff]

theorem reserved_shape_boolTrue :
    builtins.reserved_shape (toStr "Bool.true") = Result.ok (some (0#usize, .Constructor (toStr "Bool") 0#usize 0#usize)) := by
  unfold builtins.reserved_shape
  simp (disch := (rw [U32.max_eq]; decide)) [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, toStr_eq_iff]

theorem reserved_shape_boolFalse :
    builtins.reserved_shape (toStr "Bool.false") = Result.ok (some (0#usize, .Constructor (toStr "Bool") 0#usize 0#usize)) := by
  unfold builtins.reserved_shape
  simp (disch := (rw [U32.max_eq]; decide)) [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, toStr_eq_iff]

theorem sliceEq_u32_true {a b : Slice U32} (h : StdModel.sliceEq core.cmp.PartialEqU32 a b = Result.ok true) :
    a.val = b.val := by
  unfold StdModel.sliceEq at h
  split at h
  · rename_i hlen
    have key : ∀ (xs ys : List U32), xs.length = ys.length →
        List.allM (fun (p : U32 × U32) => core.cmp.PartialEqU32.eq p.1 p.2) (xs.zip ys) = Result.ok true → xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys hl _; cases ys <;> simp_all
      | cons x xs ih =>
        intro ys hl hall
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          simp only [List.zip_cons_cons, List.allM] at hall
          obtain ⟨c, hc, hall⟩ := bind_eq_ok hall
          have hc' : c = decide (x = y) := by
            have := Result.ok_injective (hc.symm.trans (by simp [core.cmp.impls.PartialEqU32.eq, liftFun2] :
              core.cmp.PartialEqU32.eq x y = Result.ok (decide (x = y))))
            exact this
          subst hc'
          by_cases hxy : x = y
          · subst hxy
            simp only [decide_true] at hall
            rw [ih ys (by simpa using hl) hall]
          · simp only [hxy, decide_false] at hall
            cases Result.ok_injective hall
    exact key a.val b.val hlen h
  · cases Result.ok_injective h

/-- The kind an accepted `builtins::validate` gives a declaration whose name text has a reserved shape. -/
def ShapeKind (ev : env.Environment) (d : env.Decl) : builtins.Shape → Prop
  | .Inductive np ni expected => ∃ params indices ctors r1 r2 r3 all r4 r5,
      d.kind = .Inductive params indices ctors r1 r2 r3 all r4 r5 ∧ params = np ∧ indices = ni ∧
      all.val = [d.name] ∧ builtins.ctors_match ev (alloc.vec.Vec.deref ctors) expected = Result.ok true
  | .Constructor _ _ _ => ∃ induct params fields, d.kind = .Constructor induct params fields
  | .Axiom => True
  | .VLeanAccepted => d.kind = .Opaque
  | .VLeanSound => d.kind = .Axiom

/-- `builtins::validate` (`builtins.rs:88-120`): an accepted declaration with a reserved shape has the
shape's kind; an inductive is its own single-member family with the reserved constructor names. -/
theorem validate_shape_kind {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str} {a : Usize} {sh : builtins.Shape}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names
      (UScalar.cast .Usize d.name) = Result.ok nm)
    (hs : builtins.reserved_shape nm = Result.ok (some (a, sh)))
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) : ShapeKind ev d sh := by

  have hname' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
      ev.names (UScalar.cast .Usize d.name) = Result.ok nm := hname
  obtain ⟨hu, hp⟩ := validate_shape_safe hname hs h
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok, hname', alloc.sync.Arc.as_ref, hs] at h
  obtain ⟨q, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hsh, h⟩ := bind_eq_ok h
  have : s = Sum.inl (some (a, sh)) := by
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsh
      exact (Result.ok_injective hsh).symm
    · simp only [↓reduceIte] at hsh
      exact (Result.ok_injective hsh).symm
  subst this
  simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h
  change (if (d.params.len != a) = true then _ else _) = _ at h
  split at h
  · iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases sh with
  | Axiom => trivial
  | VLeanAccepted | VLeanSound =>
    simp only at hs1
    split at hs1
    · rename_i kind; exact kind
    · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      simp only at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
  | Constructor parent np nf =>
    simp only at hs1
    split at hs1
    · exact ⟨_, _, _, ‹_›⟩
    · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      simp only at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
  | Inductive np ni expected =>
    simp only at hs1
    split at hs1
    · rename_i params indices ctors r1 r2 r3 all r4 r5 hk
      split at hs1
      · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        simp only at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      rename_i hpar
      split at hs1
      · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        simp only at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      rename_i hind
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hpar hind
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
      cases b with
      | true =>
        simp only [↓reduceIte] at hs1
        iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        simp only at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        obtain ⟨b1, hb1, hs1⟩ := bind_eq_ok hs1
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          simp only at h
          cases (Prod.mk.inj (Result.ok_injective h)).1
        | true =>
          refine ⟨params, indices, ctors, r1, r2, r3, all, r4, r5, hk, hpar, hind, ?_, hb1⟩
          unfold alloc.vec.Vec.as_slice at hs2
          cases Result.ok_injective hs2
          unfold Shared0Slice.Insts.CoreCmpPartialEqArray.ne at hb
          obtain ⟨e, he, hb⟩ := bind_eq_ok hb
          have he' : e = true := by
            cases e
            · cases Result.ok_injective hb
            · rfl
          subst he'
          have h2 := sliceEq_u32_true he
          exact h2
    · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      simp only at h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-- An accepting `ctors_match` loop reads, at every remaining position, the expected constructor name. -/
theorem ctors_match_loop_inr (ctors : Slice U32) (ev : env.Environment) (exp : builtins.Ctors) :
    ∀ (i : Usize), builtins.ctors_match_loop ctors ev exp i = Result.ok (Sum.inr ()) →
      ∀ (j : Usize), i.val ≤ j.val → j.val < ctors.val.length →
        ∃ c nm, ctors.val[j.val]? = some c ∧
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names (UScalar.cast .Usize c) = Result.ok nm ∧
          builtins.Ctors.name exp j = Result.ok nm := by
  partial_induct builtins.ctors_match_loop
  intro loop ih i h j hij hj
  beta_reduce at h
  simp only [] at h
  split at h
  · rename_i hlt
    simp only [env.Environment.impl.names, lift, alloc.sync.Arc.as_ref, bind_ok] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hne : core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr a1 s1 = Result.ok (!decide (a1 = s1)) := by
      simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, Str.Insts.CoreCmpPartialEqStr.eq]
    rw [hne, bind_ok] at h
    by_cases hsame : a1 = s1
    · subst hsame
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hiv : i.val < ctors.val.length := by simpa [Slice.len] using hlt
      by_cases hji : j.val = i.val
      · have hje : j = i := UScalar.eq_of_val_eq hji
        subst hje
        exact ⟨c, a1, Layered.Nbe.slice_index_usize_eq hc, ha1, hs1⟩
      · have hv : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
            have hp := ctors.property
            have h1 : (1#usize : Usize).val = 1 := rfl
            rw [h1]; omega)
        exact ih _ h j (by rw [hv]; omega) hj
    · simp only [hsame, decide_false, Bool.not_false, ↓reduceIte] at h
      cases Result.ok_injective h
  · cases Result.ok_injective h
    exfalso
    rename_i hge
    have : ctors.val.length ≤ i.val := by simpa [Slice.len] using hge
    omega

/-- The constructor names `ctors_match` accepts for the reserved `Nat` family. -/
theorem ctors_match_nat {ev : env.Environment} {ctors : Slice U32}
    (h : builtins.ctors_match ev ctors .Nat = Result.ok true) :
    ∃ z s, ctors.val = [z, s] ∧
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names (UScalar.cast .Usize z) =
        Result.ok (toStr "Nat.zero") ∧
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names (UScalar.cast .Usize s) =
        Result.ok (toStr "Nat.succ") := by
  unfold builtins.ctors_match at h
  simp only [builtins.Ctors.len, bind_ok] at h
  split at h
  · cases Result.ok_injective h
  rename_i hlen
  have hl : ctors.val.length = 2 := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
    simpa [Slice.len] using congrArg UScalar.val hlen
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | inl _ => cases Result.ok_injective h
  | inr u =>
    cases u
    obtain ⟨c0, n0, h0, hn0, hm0⟩ := ctors_match_loop_inr ctors ev .Nat 0#usize hr 0#usize (by simp) (by simp [hl])
    obtain ⟨c1, n1, h1, hn1, hm1⟩ := ctors_match_loop_inr ctors ev .Nat 0#usize hr 1#usize (by simp) (by simp [hl])
    simp only [builtins.Ctors.name] at hm0 hm1
    cases Result.ok_injective hm0
    cases Result.ok_injective hm1
    match hc : ctors.val, hl with
    | [z, s], _ =>
      rw [hc] at h0 h1
      simp at h0 h1
      subst h0 h1
      exact ⟨_, _, rfl, hn0, hn1⟩

end Layered.Check
