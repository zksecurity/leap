import Aeneas

set_option warn.classDefReducibility false

nested_defs
example : before = 0 := by simp only [bool_to_prop]
example : after = 0 := by simp only [bool_to_prop]
example : Nonempty (Nested 1) := ⟨inferInstance⟩

section
nested_scope
example : plain = 0 := by simp only [bool_to_prop]
example : tagged = 0 := by
  fail_if_success simp only [bool_to_prop]
  rfl
example : Nonempty (Nested 2) := ⟨inferInstance⟩
end
example : plain = 0 := by
  fail_if_success simp only [bool_to_prop]
  rfl
example : tagged = 0 := by simp only [bool_to_prop]

nested_section
example : plain = 0 := by
  fail_if_success simp only [bool_to_prop]
  rfl
example : Nonempty (Nested 3) := ⟨inferInstance⟩
