module

public import Interface.Sets
public import Interface.Data

/-! Lemmas of several simp sets, taking turns, and `grind` lemmas, with and without universe levels. -/

public section

namespace Interface

@[expose] def twice (xs : List α) : List α := xs ++ xs

@[simp, first_set] theorem length_twice (xs : List α) : (twice xs).length = 2 * xs.length := by
  simp [twice]; omega

@[second_set] theorem twice_nil : twice ([] : List α) = [] := rfl

@[first_set] theorem mem_twice {x : α} {xs : List α} : x ∈ twice xs ↔ x ∈ xs := by simp [twice]

@[second_set ←] theorem twice_map (f : α → β) (xs : List α) : twice (xs.map f) = (twice xs).map f := by
  simp [twice]

@[grind =] theorem twice_append_length (xs ys : List α) : (twice (xs ++ ys)).length = 2 * (xs.length + ys.length) := by
  simp

@[grind →] theorem count_pos_of_lt {c : Counter} (h : c.step < c.count) : 0 < c.count := by omega

end Interface
