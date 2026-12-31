module

public meta import Lean.Elab.Command

public section

/-- `lemma`, as Mathlib has it. -/
macro (name := lemmaCommand) mods:declModifiers "lemma " id:declId sig:declSig val:declVal : command =>
  `($mods:declModifiers theorem $id $sig $val)

macro "two_theorems " a:ident b:ident : command =>
  `(theorem $a : True := trivial
    theorem $b : True := trivial)

macro "twins " a:ident b:ident sig:declSig val:declVal : command =>
  `(theorem $a $sig $val
    theorem $b $sig $val)
