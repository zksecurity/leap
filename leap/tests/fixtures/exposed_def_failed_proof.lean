module
@[expose] public section

/-! A tactic that throws in a proof of an exposed definition leaves the proof's metavariable open (`runTactic` runs it on
a goal of its own). The kernel refuses the definition for that, also when its value still mentions the definition itself
or a section variable that it doesn't take. -/

class C (n : Nat) : Prop where
  pos : 0 < n

def pick {L : Type} [Inhabited L] (b : Nat → L) [C 1] (i : Nat) : L := b i

section
variable {L : Type} [Inhabited L] (b : Nat → L) [h : C 1] [unused : C 2]

def underBinder (i : Nat) : Nat → {m : L // m = b i} := fun j => ⟨pick b i, by fail⟩

def direct (i : Nat) : {m : L // m = b i} := ⟨pick b i, by fail⟩
end

example : True := trivial
