/- The scoped instance of `N` was registered before `b` was reducible, that of `M` after: only their keys differ. -/
axiom Carrier : Type
axiom a : Carrier
noncomputable def b := a
class Family (_ : Carrier) : Prop
axiom memberB : Family b

namespace N
attribute [scoped instance] memberB
end N

namespace M
attribute [reducible] b
attribute [scoped instance] memberB
end M

section
open scoped M
/-- info: memberB -/
#guard_msgs in
#synth Family b
theorem found : Family b := inferInstance
end

section
open scoped N
/--
error: failed to synthesize
  Family b

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Family b
end
