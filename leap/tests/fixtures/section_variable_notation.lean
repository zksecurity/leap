import Lean

/-! A `variable` whose type is a local notation or macro for an earlier section variable (#1632). The `variable` command finds the
earlier one and says nothing. Where the variables are elaborated again, for a declaration, stock's `F✝` isn't known yet: the type has
`sorry`, without a message, and only a declaration that uses the variable gets the warning. -/

variable {F : Type} [Inhabited F]
local notation "Lists" => List F
macro "Elem" : term => `(F)

section
variable {A B : Lists} {n : Nat} (o : Option Lists)

theorem unused (A : Lists) : A = A := rfl
def pick (_x : Lists) : Lists := [default]
example (a : Elem) (l : Lists) : a :: l ≠ [] := by simp
#check A

structure Pair where
  left : Lists
  right : left = left

inductive Tag (l : Lists) | mk : Tag l

instance (l : Lists) : Inhabited (Tag l) := ⟨.mk⟩
end

section
variable (x : Lists) (h : x = x)
theorem used : x = x := rfl
#print axioms used
axiom ax : x = x
#check @ax
end

section
variable (i : Inhabited Elem)
variable [i]
#check i
end

section
variable {α : Type} [Inhabited α] (a : α) (h : a = a := by exact rfl) (n : Nat := 3)
axiom defaults : h = h ∧ n = n
inductive Defaults | mk (e : h = h) (m : n = n) : Defaults
structure DefaultFields where
  e : h = h
  m : Fin n
#check @defaults
#check @Defaults.mk
#check @DefaultFields.mk
end
