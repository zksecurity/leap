/- An instance answer has the binder names of the goal it was found for. What a theorem's proof finds ends with the
proof, which starts from the answers of its signature's environment. -/
class Family (f : Nat → Nat) : Prop
instance found (f : Nat → Nat) : Family f := ⟨⟩
def Holds (f : Nat → Nat) [Family f] : Prop := True
opaque p : Nat → Nat
opaque q : Nat → Nat
opaque r : Nat → Nat
opaque s : Nat → Nat
opaque t : Nat → Nat
opaque u : Nat → Nat
set_option pp.explicit true

theorem first : True ∧ Family (fun x => p x) := ⟨trivial, inferInstance⟩
theorem second : True ∧ Family (fun y => p y) := ⟨trivial, inferInstance⟩
/--
info: theorem second : And True (Family fun y => p y) :=
@And.intro True (Family fun y => p y) trivial (@inferInstance (Family fun y => p y) (found fun y => p y))
-/
#guard_msgs in
#print second

-- A definition's answers stay.
abbrev kept : Family (fun x => q x) := inferInstance
theorem afterKept : True ∧ Family (fun y => q y) := ⟨trivial, inferInstance⟩
/--
info: theorem afterKept : And True (Family fun y => q y) :=
@And.intro True (Family fun y => q y) trivial (@inferInstance (Family fun y => q y) (found fun x => q x))
-/
#guard_msgs in
#print afterKept

-- So do those of a theorem's statement, for its own proof too.
theorem statement : Holds (fun x => r x) ∧ Family (fun y => r y) := ⟨trivial, inferInstance⟩
/--
info: theorem statement : And (@Holds (fun x => r x) ⋯) (Family fun y => r y) :=
@And.intro (@Holds (fun x => r x) (found fun x => r x)) (Family fun y => r y) trivial
  (@inferInstance (Family fun y => r y) (found fun x => r x))
-/
#guard_msgs in
#print statement
theorem afterStatement : True ∧ Family (fun z => r z) := ⟨trivial, inferInstance⟩
/--
info: theorem afterStatement : And True (Family fun z => r z) :=
@And.intro True (Family fun z => r z) trivial (@inferInstance (Family fun z => r z) (found fun x => r x))
-/
#guard_msgs in
#print afterStatement

-- A proof uses its answers again.
theorem within : Family (fun x => s x) ∧ Family (fun y => s y) := ⟨inferInstance, inferInstance⟩
/--
info: theorem within : And (Family fun x => s x) (Family fun y => s y) :=
@And.intro (Family fun x => s x) (Family fun y => s y) (@inferInstance (Family fun x => s x) (found fun x => s x))
  (@inferInstance (Family fun y => s y) (found fun x => s x))
-/
#guard_msgs in
#print within

-- Tactics search in the proof as well.
theorem byTactic : True ∧ Family (fun x => t x) := by constructor; trivial; infer_instance
theorem afterTactic : True ∧ Family (fun y => t y) := by exact ⟨trivial, inferInstance⟩
/--
info: theorem afterTactic : And True (Family fun y => t y) :=
@And.intro True (Family fun y => t y) trivial (@inferInstance (Family fun y => t y) (found fun y => t y))
-/
#guard_msgs in
#print afterTactic

-- Without `Elab.async` there is no branch.
set_option Elab.async false in
theorem synchronous : True ∧ Family (fun x => u x) := ⟨trivial, inferInstance⟩
theorem afterSynchronous : True ∧ Family (fun y => u y) := ⟨trivial, inferInstance⟩
/--
info: theorem afterSynchronous : And True (Family fun y => u y) :=
@And.intro True (Family fun y => u y) trivial (@inferInstance (Family fun y => u y) (found fun x => u x))
-/
#guard_msgs in
#print afterSynchronous
