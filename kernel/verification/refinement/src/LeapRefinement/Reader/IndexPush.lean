module

public import LeapRefinement.Reader.IndexLookup

/-! # Appending at an unoccupied dense boundary -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

variable {m m' : parse.IndexMap} {v : Std.U32}

private theorem dense_room (m : parse.IndexMap) (v : Std.U32) (room : L m < Usize.max) :
    ∃ d, m.dense.push v = .ok d ∧ d.val = m.dense.val ++ [v] := by
  have limit : m.dense.val.length + 1 ≤ Usize.max := by unfold L at room; omega
  have ok : ∃ d, m.dense.push v = .ok d := by
    unfold alloc.vec.Vec.push
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i h
      simp [limit] at h
  obtain ⟨d, eq⟩ := ok
  exact ⟨d, eq, vec_push_val eq⟩

private theorem next_length (room : L m < Usize.max) (clear : ClearNext m)
    (id : m'.identity.val ≤ 2 ^ 32) (len : L m' = L m + 1) (sp : m'.sparse = m.sparse) :
    Bounded m' := by
  refine ⟨id, len.le.trans room, ?_⟩
  intro k x mem
  rw [sp] at mem
  rw [len]
  exact clear k x mem

theorem succ_val {x : Std.Usize} (room : x.val < Usize.max) :
    (Std.Usize.wrapping_add x 1#usize).val = x.val + 1 := by
  rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size]
  exact Nat.mod_eq_of_lt (usize_lt_pow_of_le_max room)

private theorem push_dense (b : Bounded m) (room : L m < Usize.max) (clear : ClearNext m)
    (go : m.push_fresh v = (do
      let d ← m.dense.push v
      pure { m with dense := d })) :
    ∃ r : parse.IndexMap, m.push_fresh v = .ok r ∧ Bounded r ∧ L r = L m + 1 ∧
      r.sparse = m.sparse ∧ r.undo = m.undo := by
  obtain ⟨d, hd, val⟩ := dense_room m v room
  have len : L {m with dense := d} = L m + 1 := by simp [L, val, Nat.add_assoc]
  refine ⟨_, ?_, next_length (m' := {m with dense := d}) room clear b.1 len rfl, len, rfl, rfl⟩
  rw [go, hd, Std.bind_ok]
  rfl

/-- A push with room and an unoccupied boundary succeeds and increases the length by one. -/
theorem push (w64 : System.Platform.numBits = 64) (b : Bounded m) (v : Std.U32)
    (room : L m < Usize.max) (clear : ClearNext m) :
    ∃ r : parse.IndexMap, m.push_fresh v = .ok r ∧ Bounded r ∧ L r = L m + 1 ∧
      r.sparse = m.sparse ∧ r.undo = m.undo := by
  by_cases e : m.dense.val.isEmpty = true
  · by_cases eq : UScalar.cast .Usize v = m.identity
    · have old : m.identity.val < 2 ^ 32 := by
        rw [← eq, UScalar.cast_val_eq, show UScalarTy.Usize.numBits = 64 by simp [UScalarTy.numBits, w64]]
        have hv := v.hBounds
        rw [UScalarTy.U32_numBits_eq] at hv
        exact lt_of_le_of_lt (Nat.mod_le _ _) hv
      have inc := succ_val (x := m.identity) (by unfold L at room; omega)
      have len : L {m with identity := Std.Usize.wrapping_add m.identity 1#usize} = L m + 1 := by
        simp only [L, inc]; omega
      refine ⟨_, ?_, next_length room clear (inc.le.trans old) len rfl, len, rfl, rfl⟩
      simp only [parse.IndexMap.push_fresh, alloc.vec.Vec.is_empty, Std.bind_ok, e, lift, eq,
        ↓reduceIte]
    · apply push_dense b room clear
      simp only [parse.IndexMap.push_fresh, alloc.vec.Vec.is_empty, Std.bind_ok, e, lift,
        ite_eq_right eq, ↓reduceIte]
      rfl
  · apply push_dense b room clear
    simp only [parse.IndexMap.push_fresh, alloc.vec.Vec.is_empty, Std.bind_ok, ite_eq_right e]
    rfl

theorem push_value (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (room : L m < Usize.max) (clear : ClearNext m) (h : m.push_fresh v = .ok m') :
    Bounded m' ∧ L m' = L m + 1 ∧ m'.sparse = m.sparse ∧ m'.undo = m.undo := by
  obtain ⟨r, hr, post⟩ := push w64 b v room clear
  cases Result.ok_injective (hr.symm.trans h)
  exact post

end LeapRefinement.Reader.IndexBounds
