/-! Instances near the size limit (`synthInstance.maxSize`), after searches that left answers for their parts: the size of an answer is the one that a
search without them counts. -/
abbrev OccTag : Type := Bool × Bool
abbrev NodeTag : Type := OccTag ⊕ OccTag ⊕ Bool
abbrev VTag : Type := NodeTag ⊕ (OccTag × Fin 4)

def partThenPair (x y : VTag × VTag) : Nat := (if x.1 = y.1 then 1 else 0) + (if (x.1, x.2) = (y.1, y.2) then 1 else 0)
def part (a b : VTag) : Decidable (a = b) := inferInstance
def pair (a b : VTag × VTag) : Decidable (a = b) := inferInstance
def pairAgain (a b : VTag × VTag) : Decidable (a = b) := inferInstance

/-- A pair whose part was searched for before, under each of the limits. -/
macro "limits " ns:num* : command => return ⟨Lean.mkNullNode (← ns.mapM fun n => `(command|
  set_option synthInstance.maxSize $n in
  example (a b : VTag) (x y : VTag × VTag) : Nat := (if a = b then 1 else 0) + (if x = y then 1 else 0)))⟩
limits 115 116 120 127

/-- error: failed to synthesize instance of type class
  Decidable (x = y)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
set_option synthInstance.maxSize 114 in
example (a b : VTag) (x y : VTag × VTag) : Nat := (if a = b then 1 else 0) + (if x = y then 1 else 0)

/-- error: failed to synthesize instance of type class
  Decidable (x = y)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (a b : VTag) (x y : VTag × VTag × VTag) : Nat := (if a = b then 1 else 0) + (if x = y then 1 else 0)
