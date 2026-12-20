module

public import LeapRefinement.Reader.CounterRegister

/-! # Decimal bytes written by the extracted counter encoder -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Counter

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models
open LeapRefinement.Reader.ExactNat

abbrev DecimalBuffer := Std.Array Std.U8 20#usize

theorem rem_digit {v i : Std.Usize} (rem : v % 10#usize = Result.ok i) :
    (UScalar.cast .U8 i).val = v.val % 10 := by
  have spec := UScalar.rem_spec v (y := 10#usize) (by decide)
  rw [rem, WP.spec_ok] at spec
  change i.val = v.val % 10 at spec
  rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, spec, Nat.mod_eq_of_lt (by omega)]

theorem updated {n : Std.Usize} {a r : Std.Array Std.U8 n} {i : Std.Usize} {b : Std.U8}
    (h : Std.Array.update a i b = .ok r) :
    r.val = a.val.set i.val b := by
  rw [Std.Array.update] at h
  split at h
  · simp at h
  · cases Result.ok_injective h
    rw [Std.Array.from_val]

private theorem loop_digits (n : Std.Usize) :
    ∀ (buf : DecimalBuffer) (v p : Std.Usize) (out : DecimalBuffer) (q : Std.Usize),
      p.val ≤ 20 → v.val < 10 ^ p.val →
      parse.DecimalCounter.encode_loop n buf v p = .ok (out, q) →
      ∃ ds, out.val.drop q.val = ds ++ buf.val.drop p.val ∧ Digits ds ∧
        q.val + ds.length = p.val ∧ natOfDigitBytes ds = v.val := by
  partial_induct Kernel.parse.DecimalCounter.encode_loop
  intro _ ih buf v p out q le fits h
  dsimp only at h
  split at h
  · rename_i gt
    have vp : 0 < v.val := gt
    have pp : 0 < p.val := by
      by_contra! h0
      rw [show p.val = 0 by omega, pow_zero] at fits
      omega
    let j := Std.Usize.wrapping_sub p 1#usize
    have step : j.val + 1 = p.val := pred_val pp
    simp only [lift, Std.bind_ok] at h
    obtain ⟨i, rem, h⟩ := bind_eq_ok h
    obtain ⟨a, update, h⟩ := bind_eq_ok h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨y, hy, val⟩ := UScalar.div_spec v (y := 10#usize) (by decide)
    cases Result.ok_injective (hx.symm.trans hy)
    change x.val = v.val / 10 at val
    have small : x.val < 10 ^ j.val := by
      rw [val, Nat.div_lt_iff_lt_mul (by decide : 0 < 10), ← pow_succ, step]
      exact fits
    obtain ⟨ds, eq, good, size, num⟩ := ih a x j out q (by omega) small h
    let b := Std.U8.wrapping_add 48#u8 (UScalar.cast .U8 i)
    have digit : b.val = 48 + v.val % 10 := by
      unfold b
      rw [Std.U8.wrapping_add, UScalar.wrapping_add_val_eq, rem_digit rem,
        UScalar.size, UScalarTy.U8_numBits_eq, show (48#u8).val = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
    refine ⟨ds ++ [b], ?_, ?_, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
    · have lt : j.val < buf.val.length := by have sz : buf.val.length = 20 := buf.property; omega
      have set : a.val = buf.val.set j.val b := updated update
      rw [eq, set, List.drop_set, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
        List.drop_eq_getElem_cons lt, step, List.append_assoc]
      rfl
    · intro z mem
      rcases List.mem_append.mp mem with l | r
      · exact good z l
      · obtain rfl := List.mem_singleton.mp r
        unfold Digit
        omega
    · rw [decimal_snoc, num, val, digit]
      omega
  · rename_i ge
    have vz : v.val = 0 := Nat.eq_zero_of_not_pos ge
    cases Result.ok_injective h
    exact ⟨[], rfl, by simp [Digits], rfl, vz.symm⟩

theorem written {n p : Std.Usize} {a : DecimalBuffer}
    (h : (if n = 0#usize then do
            let a ← Std.Array.update (Std.Array.repeat 20#usize 0#u8) 19#usize 48#u8
            Result.ok (a, 19#usize)
          else parse.DecimalCounter.encode_loop n (Std.Array.repeat 20#usize 0#u8) n 20#usize) =
            .ok (a, p)) :
    ∃ ds, a.val.drop p.val = ds ∧ Digits ds ∧ 0 < ds.length ∧
      (Std.Usize.wrapping_sub 20#usize p).val = ds.length ∧ natOfDigitBytes ds = n.val := by
  have sub (le : p.val ≤ 20) : (Std.Usize.wrapping_sub 20#usize p).val = 20 - p.val := by
    have big : 20 < UScalar.size .Usize := by rw [UScalar.size]; exact (20#usize).hBounds
    rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq, show (20#usize).val = 20 from rfl,
      show 20 + (UScalar.size .Usize - p.val) = 20 - p.val + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  split at h
  · rename_i eq
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨[48#u8], ?_, ?_, by decide, sub (by decide), ?_⟩
    · rw [updated hr]
      rfl
    · intro b mem
      obtain rfl := List.mem_singleton.mp mem
      unfold Digit
      decide
    · rw [eq]; rfl
  · rename_i ne
    have ub : UScalarTy.Usize.numBits ≤ 64 := by
      rcases System.Platform.numBits_eq with hw | hw <;> simp [UScalarTy.numBits, hw]
    have fits : n.val < 10 ^ (20#usize).val :=
      n.hBounds.trans_le ((Nat.pow_le_pow_right (by decide) ub).trans (by decide))
    obtain ⟨ds, eq, good, size, val⟩ := loop_digits n _ _ _ a p (by decide) fits h
    change p.val + ds.length = 20 at size
    refine ⟨ds, ?_, good, ?_, by rw [sub (by omega)]; omega, val⟩
    · rw [eq, List.drop_eq_nil_of_le (Std.Array.repeat 20#usize 0#u8).property.le,
        List.append_nil]
    · cases ds with
      | nil => exact False.elim (ne (UScalar.eq_of_val_eq val.symm))
      | cons => exact Nat.succ_pos _

theorem written_slice {a : DecimalBuffer} {p : Std.Usize} {s : Slice Std.U8}
    (cut : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a ⟨p,20#usize⟩ = .ok s) :
    s.val = a.val.drop p.val := by
  change core.slice.index.SliceIndexRangeUsizeSlice.index ⟨p,20#usize⟩ a.to_slice = _ at cut
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at cut
  split at cut
  · cases Result.ok_injective cut
    rw [Slice.from_val, List.slice, Std.Array.to_slice, Slice.from_val]
    exact List.take_of_length_le (by rw [List.length_drop, a.property])
  · simp at cut

theorem suffix_written {ds tail : List Std.U8} {i : Std.Usize} {a b c : PairBuffer}
    (layout : a.val = ds ++ tail) (size : i.val = ds.length) (le : ds.length ≤ 14)
    (u : Std.Array.update a i 125#u8 = .ok b)
    (v : Std.Array.update b (Std.Usize.wrapping_add i 1#usize) 10#u8 = .ok c) :
    ∃ rest, c.val = ds ++ [125#u8, 10#u8] ++ rest := by
  have room : i.val < Usize.max := by
    have low : 16 ≤ Usize.max := by
      rcases System.Platform.numBits_eq with hw | hw <;> simp [Usize.max, Usize.numBits, hw]
    omega
  have bound : a.val.length = 16 := a.property
  rw [layout, List.length_append] at bound
  obtain ⟨x, y, rest, eq⟩ : ∃ x y rest, tail = x :: y :: rest := by
    cases tail with
    | nil => simp at bound; omega
    | cons x tail =>
      cases tail with
      | nil => simp at bound; omega
      | cons y rest => exact ⟨x, y, rest, rfl⟩
  refine ⟨rest, ?_⟩
  rw [updated v, updated u, layout, eq, succ_val room, size, List.set_append_right _ _ le_rfl,
    List.set_append_right _ _ (by omega), Nat.sub_self, Nat.add_sub_cancel_left, List.append_assoc]
  rfl

end LeapRefinement.Reader.IndexBounds.Counter
