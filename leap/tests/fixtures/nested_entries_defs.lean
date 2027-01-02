import Lean
open Lean Meta Elab Command Term

class Nested (n : Nat) where
  x : Nat

def plain : Nat := 0
def tagged : Nat := 0
attribute [bool_to_prop] tagged

/-- Defines `n := value` with the attribute `attr`, by Lean's functions rather than a command. -/
def define (n : Name) (type value : Expr) (attr : TermElabM Syntax) : TermElabM Unit := do
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  enableRealizationsForConst n
  applyAttributes n (← elabAttrs #[← attr])

elab "instance_of " k:num : command => liftTermElabM do
  let name := .mkSimple s!"nested{k.getNat}"
  let k := mkNatLit k.getNat
  define name (mkApp (mkConst ``Nested) k) (mkApp2 (mkConst ``Nested.mk) k k) `(Parser.Term.attrInstance| instance)

elab "simp_def " n:ident : command => liftTermElabM do
  define n.getId (mkConst ``Nat) (mkNatLit 0) `(Parser.Term.attrInstance| $(mkIdent `bool_to_prop):ident)

elab "nested_defs" : command => do
  elabCommand (← `(simp_def $(mkIdent `before)))
  elabCommand (← `(instance_of 1))
  elabCommand (← `(simp_def $(mkIdent `after)))

elab "nested_scope" : command => do
  elabCommand (← `(instance_of 2))
  elabCommand (← `(attribute [local $(mkIdent `bool_to_prop):ident] $(mkIdent `plain)))
  elabCommand (← `(attribute [-$(mkIdent `bool_to_prop):ident] $(mkIdent `tagged)))

elab "nested_section" : command => do
  elabCommand (← `(instance_of 3))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local $(mkIdent `bool_to_prop):ident] $(mkIdent `plain)))
  elabCommand (← `(end))
