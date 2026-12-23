opaque a : Nat
def c (n : Nat) : Nat := n
class Same (x y : Nat) : Prop
instance (x : Nat) : Same x x := ⟨⟩
class Equal (x y : Nat) : Prop
instance (x : Nat) : Equal x x := ⟨⟩

class Foo : Prop
unif_hint [Foo] where |- c a =?= a

axiom foo : Foo

/--
error: failed to synthesize instance of type class
  Equal a (c a)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
theorem first : Same a (c a) ∧ Equal a (c a) :=
  ⟨(letI : Foo := foo; inferInstance), inferInstance⟩

/--
error: failed to synthesize
  Equal a (c a)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Equal a (c a)

/--
error: failed to synthesize instance of type class
  Same a (c a)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
theorem second : Same a (c a) ∧ Equal a (c a) :=
  ⟨inferInstance, (letI : Foo := foo; inferInstance)⟩
