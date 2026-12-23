/- `member` is a local instance three times. Its key has `a` where `b` is reducible when the attribute runs, else `b`. -/
set_option allowUnsafeReducibility true
opaque a : Nat
def b : Nat := a
class Family (_ : Nat) : Prop
theorem member : Family b := ⟨⟩

section
attribute [local reducible] b
attribute [local instance] member
/-- info: member -/
#guard_msgs in
#synth Family a
theorem unfolded : Family b := inferInstance
end

section
attribute [local instance] member
/--
error: failed to synthesize
  Family a

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Family a
/-- info: member -/
#guard_msgs in
#synth Family b
theorem folded : Family b := inferInstance
end

section
attribute [local reducible] b
attribute [local instance] member
/-- info: member -/
#guard_msgs in
#synth Family a
theorem again : Family a := inferInstance
end

-- A key's constant can have an opening guillemet in its name.
axiom «a«b» : Nat
axiom quoted : Family «a«b»
section
attribute [local instance] quoted
/-- info: quoted -/
#guard_msgs in
#synth Family «a«b»
end
attribute [instance] quoted
theorem «global» : Family «a«b» := inferInstance

-- A type without a constant at its root has no class to be found by.
class Plain : Prop
axiom «root.less» : no_index Plain
/--
error: invalid instance `«root.less»`, its type does not reduce to an application of a constant at reducible transparency
  Plain
-/
#guard_msgs in
attribute [local instance] «root.less»
/--
error: invalid instance `«root.less»`, its type does not reduce to an application of a constant at reducible transparency
  Plain
-/
#guard_msgs in
attribute [instance] «root.less»
