import Layered.Check.AddTyped

/-!
# The records `add_typed` builds (`inductive.rs:724-759`)

`add_typed` turns each type of a block into an `Ind` and each constructor into a `Ctor`. These lemmas state the
records exactly: the declaration `Signature::into_decl` returns, and the remaining fields as the lowering sets them.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- `add_typed`'s constructor loop (`inductive.rs:746-757`), run to its end: it appends one `Ctor` for each remaining
constructor, in order, built from `Signature::into_decl` of the constructor's signature, the type's name, the
constructor's position among its type's constructors, the block's parameter count and the constructor's fields. -/
theorem add_typed_ctors_records (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32)
    (inds : alloc.vec.Vec inductive.Ind) (iter1 : alloc.vec.into_iter.IntoIter declaration.Inductive) (i1 : U32)
    (b b1 b2 b3 b4 b5 : Bool) (nm : U32) :
    ∀ iter (ctors ctors' : alloc.vec.Vec inductive.Ctor),
      inductive.add_typed_loop0_loop0 iter input i names inds ctors iter1 i1 b b1 b2 b3 b4 b5 nm = Result.ok (.inl ctors') →
      ∃ tail, ctors'.val = ctors.val ++ tail ∧
        List.Forall₂ (fun (p : declaration.Constructor × Nat) (c : inductive.Ctor) =>
          declaration.Signature.into_decl p.1.signature input .Axiom p.1.unsafe_ false = .ok (.Ok c.d) ∧
          c.induct = nm ∧ c.index.val = p.2 ∧ c.params.val = i.val ∧ c.fields.val = p.1.fields.val)
          (iter.iter.val.zipIdx iter.count.val) tail := by
  partial_induct inductive.add_typed_loop0_loop0
  intro loop ih iter ctors ctors' h
  obtain ⟨⟨o, iter2⟩, hn, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases enumIntoIter_next_count hn with ⟨rfl, hnil⟩ | ⟨cb, rfl, he, hcount⟩
  · simp only at h1
    cases Result.ok_injective h1
    exact ⟨[], by simp, by rw [hnil]; simp⟩
  · simp only at h1
    obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
    obtain ⟨r1, hme, h3⟩ := bind_eq_ok h2
    obtain ⟨s1, hs1, h4⟩ := bind_eq_ok h3
    cases r with
    | Err _ =>
      unfold core.result.Result.map_err at hme
      obtain ⟨_, -, hme⟩ := bind_eq_ok hme
      cases Result.ok_injective hme
      simp only at hs1
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs2
      cases Result.ok_injective h4
    | Ok val =>
      unfold core.result.Result.map_err at hme
      cases Result.ok_injective hme
      have hval : val.val = iter.count.val := by
        unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at hr
        split at hr
        · rename_i hle
          cases Result.ok_injective hr
          simp only [UScalar.cast_val_eq]
          have : iter.count.val < 2 ^ UScalarTy.U32.numBits := by scalar_tac
          exact Nat.mod_eq_of_lt this
        · cases Result.ok_injective hr
      simp only at hs1
      obtain ⟨r2, hid, hs2⟩ := bind_eq_ok hs1
      cases r2 with
      | Err _ =>
        cases Result.ok_injective hs2
        cases Result.ok_injective h4
      | Ok val1 =>
        simp only at hs2
        obtain ⟨i2, hi2, hs3⟩ := bind_eq_ok hs2
        obtain ⟨i3, hi3, hs4⟩ := bind_eq_ok hs3
        obtain ⟨i4, hi4, hs5⟩ := bind_eq_ok hs4
        obtain ⟨ctors1, hpush, hs6⟩ := bind_eq_ok hs5
        cases Result.ok_injective hs6
        simp only at h4
        obtain ⟨tail, htail, hF⟩ := ih _ _ _ h4
        simp only [lift] at hi2 hi3 hi4
        cases Result.ok_injective hi2
        cases Result.ok_injective hi3
        cases Result.ok_injective hi4
        let c : inductive.Ctor :=
          ⟨val1, nm, UScalar.cast .Usize val, UScalar.cast .Usize i, UScalar.cast .Usize cb.fields⟩
        refine ⟨c :: tail, by rw [htail, Layered.Nbe.vec_push hpush]; simp [c], ?_⟩
        rw [he, List.zipIdx_cons, ← hcount]
        refine List.Forall₂.cons ⟨hid, rfl, ?_, Layered.Terms.cast_usize_val i, Layered.Terms.cast_usize_val cb.fields⟩ hF
        rw [Layered.Terms.cast_usize_val, hval]

end Layered.Check
