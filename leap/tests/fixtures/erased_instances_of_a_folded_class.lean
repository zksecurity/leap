/- `Wrap` unfolds to the class when its instances are registered, and no longer when one of them is erased. -/
set_option allowUnsafeReducibility true
class Unfolded : Prop
abbrev Wrap := Unfolded
axiom first : Wrap
axiom second : Wrap

section
attribute [local instance] first second
attribute [local instance_reducible] Wrap

section
attribute [-instance] first
/-- info: second -/
#guard_msgs in
#synth Unfolded
theorem withoutFirst : Unfolded := inferInstance
end

section
attribute [-instance] second
/-- info: first -/
#guard_msgs in
#synth Unfolded
theorem withoutSecond : Unfolded := inferInstance
end
end

axiom third : Wrap
axiom fourth : Wrap
attribute [instance] third fourth
attribute [local instance_reducible] Wrap

section
attribute [-instance] third
/-- info: fourth -/
#guard_msgs in
#synth Unfolded
theorem globalWithoutFirst : Unfolded := inferInstance
end

section
attribute [-instance] fourth
/-- info: third -/
#guard_msgs in
#synth Unfolded
theorem globalWithoutSecond : Unfolded := inferInstance
end
