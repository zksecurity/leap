/-! `omit` names section variables, or instances by their types, and the theorems below leave them out. -/

set_option linter.unusedSectionVars false

class Marked (α : Type u) where
  mark : α

class Pointed (α : Type u) (n : Nat) where
  point : α

section
variable {α : Type u} [Marked α] [inst : Pointed α 1] [Pointed α 2] (x y : α) (h : x = y)

omit [Marked α] in
theorem without_marked : x = x := by rfl
#check @without_marked

omit inst in
theorem without_inst : x = x := by rfl
#check @without_inst

omit [inst : Pointed α 1] in
theorem without_named : x = x := by rfl
#check @without_named

/- The type is matched up to unification: the first item that matches a variable takes it. -/
omit [Pointed α (1 + 1)] in
theorem without_second : x = x := by rfl
#check @without_second

omit [Pointed α _] in
theorem without_pointed : x = x := by rfl
#check @without_pointed

omit [Marked α] inst [Pointed α 2] in
theorem without_any : x = x := by rfl
#check @without_any

include h
theorem with_h : y = x := by exact h.symm
#check @with_h

omit h in
theorem without_h : x = x := by rfl
#check @without_h

omit h
theorem without_h_from_here : x = x := by rfl
#check @without_h_from_here

include h
theorem with_h_again : y = x := by exact h.symm
#check @with_h_again
end

section
variable [Marked β] (b : β := by exact Marked.mark)

omit [Marked β] in
theorem auto_bound : b = b := by rfl
#check fun {β : Type} (b : β) => @auto_bound β b

omit β in
theorem omits_auto_bound : b = b := by rfl
end

section
variable {α : Type} [Marked α] (x : α)

omit z in
theorem no_such_name : x = x := by rfl

omit [Pointed α 1] in
theorem no_such_instance : x = x := by rfl

omit [Marked α] [Marked α] in
theorem named_twice : x = x := by rfl

omit [Missing α] in
theorem no_such_class : x = x := by rfl

omit [Marked x] in
theorem ill_typed : x = x := by rfl
end
