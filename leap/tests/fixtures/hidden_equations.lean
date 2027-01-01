/-! Tactics see an equation, heterogeneous or not, in a hypothesis whose type unfolds to one. -/
def Het {α β : Type} (a : α) (b : β) : Prop := HEq a b
def Hom {α : Type} (a b : α) : Prop := a = b
@[reducible] def HetR {α β : Type} (a : α) (b : β) : Prop := HEq a b
theorem t₁ (a b : Nat) (h : Het a b) : a = b := by subst h; rfl
theorem t₂ (a b : Nat) (h : Hom a b) : a = b := by subst h; rfl
theorem t₃ (a b : Nat) (h : HetR a b) : a = b := by subst h; rfl
theorem t₄ (a b : Nat) (h : Het (a + 1) (b + 1)) : a = b := by injection h
theorem t₅ (h : Het (0 : Nat) (1 : Nat)) : False := by contradiction
theorem t₆ (h : Hom (0 : Nat) (1 : Nat)) : False := by contradiction
theorem t₇ (a b : Nat) (h : Het a b) : a = b := by cases h; rfl
theorem t₈ (a b : Nat) (h : Het a b) : a = b := by subst_vars; rfl
/-- error: Tactic `subst` failed: did not find equation for eliminating 'h'

a : Nat
b : Fin 3
h : Het a b
⊢ True -/
#guard_msgs in
theorem t₉ (a : Nat) (b : Fin 3) (h : Het a b) : True := by subst h; trivial
/-- warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false` -/
#guard_msgs in
theorem t₁₀ (a : Nat) (b : Fin 3) (h : HEq a b) : True := by injections; trivial
theorem t₁₁ (a b c d : Nat) (h : HEq (a, b) (c, d)) : a = c := by injections
def SuccZero (n : Nat) : Prop := Nat.succ n = Nat.zero
def SuccZeroH (n : Nat) : Prop := HEq (Nat.succ n) Nat.zero
theorem c₁ (n : Nat) (h : SuccZero n) : False := by contradiction
theorem c₂ (n : Nat) (h : SuccZeroH n) : False := by contradiction
theorem c₃ (n : Nat) (h : HEq (Nat.succ n) Nat.zero) : False := by contradiction
/-- error: Tactic `contradiction` failed

n : Nat
b : Bool
h : n ≍ b
⊢ False -/
#guard_msgs in
theorem c₄ (n : Nat) (b : Bool) (h : HEq n b) : False := by contradiction
/-- error: Tactic `contradiction` failed

n : Nat
h : SuccZero n
⊢ False -/
#guard_msgs in
theorem c₅ (n : Nat) (h : SuccZero n) : False := by with_reducible contradiction
theorem c₆ (n : Nat) (h : SuccZero n) : False := by injection h
theorem c₇ (n : Nat) (h : SuccZeroH n) : False := by injection h
theorem c₈ (n : Nat) (h : SuccZeroH n) : False := nomatch h
