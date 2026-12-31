/-! `simp` and `split` with a `match` whose patterns mix natural number literals, `n + k` and a catch-all (#1640). -/

def literal : Nat → Nat
  | 3 => 2
  | n + 2 => n
  | _ => 7

def zero : Nat → Nat
  | 0 => 1
  | 3 => 2
  | n + 2 => n
  | _ => 7

def two : Nat → Nat → Nat
  | 0, n => n
  | 2, 3 => 1
  | n + 2, k + 1 => n + k
  | _, _ => 7

def several : Nat → Nat
  | 4 => 1
  | 6 => 2
  | n + 3 => n
  | 1 => 5
  | _ => 7

def nested : List Nat → Nat
  | [3] => 1
  | (n + 2) :: _ => n
  | _ => 7

theorem literal_three : literal 3 = 2 := by simp [literal]
theorem literal_five : literal 5 = 3 := by simp [literal]
theorem literal_one : literal 1 = 7 := by simp [literal]
theorem literal_add (n : Nat) (h : n ≠ 1) : literal (n + 2) = n := by simp [literal, h]
theorem zero_zero : zero 0 = 1 := by simp [zero]
theorem zero_five : zero 5 = 3 := by simp [zero]
theorem two_zero (n : Nat) : two 0 n = n := by simp [two]
theorem two_five : two 5 4 = 6 := by simp [two]
theorem several_six : several 6 = 2 := by simp [several]
theorem several_five : several 5 = 2 := by simp [several]
theorem several_zero : several 0 = 7 := by simp [several]
theorem nested_three : nested [3] = 1 := by simp [nested]
theorem nested_four : nested [4, 1] = 2 := by simp [nested]
theorem literal_split (n : Nat) : literal n = 2 ∨ literal n = n - 2 ∨ literal n = 7 := by
  unfold literal
  split <;> simp

#check @literal.match_1.eq_2
#check @several.eq_def
