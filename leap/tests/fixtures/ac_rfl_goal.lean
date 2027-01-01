/-! What `ac_rfl` and `ac_nf` do with goals that are equations up to associativity and commutativity, and with others. -/
/-- error: Tactic `rfl` failed: equality expected
  True

⊢ True -/
#guard_msgs in
example : True := by ac_rfl
/-- error: Tactic `rfl` failed: equality expected
  p

p : Prop
h : p
⊢ p -/
#guard_msgs in
example (p : Prop) (h : p) : p := by ac_rfl
/-- error: Tactic `rfl` failed: equality expected
  a.le b

a b : Nat
h : a ≤ b
⊢ a ≤ b -/
#guard_msgs in
example (a b : Nat) (h : a ≤ b) : a ≤ b := by ac_rfl
example (a b : Nat) : a + b = b + a := by ac_rfl
/-- error: Tactic `rfl` failed: equality expected
  (a + b).le (a + b)

a b : Nat
⊢ a + b ≤ a + b -/
#guard_msgs in
example (a b : Nat) : (a + b ≤ b + a) := by ac_rfl
/-- error: Tactic `rfl` failed: equality expected
  True

⊢ True -/
#guard_msgs in
example : True ∧ True := by ac_rfl
/-- error: Tactic `rfl` failed: equality expected
  p ↔ p

p : Prop
⊢ p ↔ p -/
#guard_msgs in
example (p : Prop) : p ↔ p := by ac_rfl
/-- error: Tactic `rfl` failed: equality expected
  ∃ c_1, a + (b + c) = (a + (b + c)) * c_1

a b c : Nat
⊢ a + (b + c) ∣ a + (b + c) -/
#guard_msgs in
example (a b c : Nat) : a + b + c ∣ c + b + a := by ac_rfl
/-- error: No goals to be solved -/
#guard_msgs in
example (a b : Nat) (f : Nat → Prop) (h : f (a + b)) : f (b + a) := by ac_nf at *; exact h
example (a b : Nat) (f : Nat → Prop) (h : f (a + b)) : f (b + a) := by ac_nf0 at h ⊢; exact h
/-- error: Tactic `rfl` failed: equality expected
  False → True

⊢ False → True -/
#guard_msgs in
example : False → True := by ac_rfl
/-- error: Tactic `rfl` failed: equality lhs
  2
is not definitionally equal to rhs
  3

⊢ 2 = 3 -/
#guard_msgs in
example : (2 : Nat) = 3 := by ac_rfl
/-- error: Tactic `rfl` failed: equality lhs
  a
is not definitionally equal to rhs
  b

α : Type
inst✝ : Subsingleton α
a b : α
⊢ a = b -/
#guard_msgs in
example (α : Type) [Subsingleton α] (a b : α) : a = b := by ac_rfl
