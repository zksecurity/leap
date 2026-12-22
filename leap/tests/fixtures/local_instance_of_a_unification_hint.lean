opaque a : Nat
def c (n : Nat) : Nat := n
class Same (x y : Nat) : Prop
instance (x : Nat) : Same x x := ⟨⟩
class Equal (x y : Nat) : Prop
instance (x : Nat) : Equal x x := ⟨⟩

class Foo : Prop
unif_hint [Foo] where |- c a =?= a

section
local instance : Foo := ⟨⟩
theorem inside : Same a (c a) ∧ Equal a (c a) := ⟨inferInstance, inferInstance⟩
end

/--
error: failed to synthesize
  Same a (c a)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Same a (c a)

/--
error: failed to synthesize
  Equal a (c a)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Equal a (c a)
