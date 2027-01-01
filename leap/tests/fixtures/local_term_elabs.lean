import Lean
open Lean Elab Term

/-! Elaborators and macros that a file adds, in one scope or for good, for syntax that Lean has its own for. -/

def constant (n : Nat) : TermElab := fun _ _ => return mkNatLit n
def seven : Macro := fun _ => `(7)
def eight : Macro := fun _ => `(8)
def declines : Macro := fun _ => Macro.throwUnsupported
/-- Expands only a term that was tried before. -/
def declinesOnce : Macro := fun _ => do
  if (← getCurrMacroScope) > 4 then `(14) else Macro.throwUnsupported

section
@[local term_elab Lean.Parser.Term.typeAscription] def ascription : TermElab := constant 1
def byAttribute : Nat := (0 : Nat)
theorem inProof : (0 : Nat) = byAttribute := by exact rfl
end
def afterSection : Nat := (0 : Nat)

namespace Rules
local elab_rules : term | `(($_ : $_)) => return mkNatLit 2
def byRules : Nat := (0 : Nat)
section
local elab_rules : term | `(($_ : $_)) => return mkNatLit 3
def innermost : Nat := (0 : Nat)
end
def outer : Nat := (0 : Nat)
end Rules
def afterNamespace : Nat := (0 : Nat)

section
attribute [local term_elab Lean.Parser.Term.app] ascription
def byLaterAttribute : Nat := Nat.succ 0
end

section
local elab_rules : term
  | `(match $_:term with $_:matchAlt) => return mkNatLit 4
  | `(fun $_ => $_) => return .lam `x (mkConst ``Nat) (mkNatLit 5) .default
def ofMatch : Nat := match 0 with | _ => 0
def ofFun : Nat → Nat := fun x => x
end

section
/-- Declines, so that Lean's own elaborator takes the term. -/
local elab_rules : term | `($_:num) => throwUnsupportedSyntax
def declined : Nat := 0
end

section
@[local term_elab Lean.Parser.Term.hole] def filled : TermElab := constant 6
def ofHole : Nat := _
end

section
attribute [local macro Lean.Parser.Term.paren] seven
attribute [local macro Lean.Parser.Term.typeAscription] eight
def ofParen : Nat := (0)
def ofAscription : Nat := (0 : Nat)
end
def afterMacros : Nat × Nat := ((0), (0 : Nat))

section
attribute [local macro Lean.Parser.Term.paren] declines
def declinedMacro : Nat → Nat := (· + (1))
end

section
-- Lean's own macros for these go before any elaborator.
local elab_rules : term
  | `($_ + $_) => return mkNatLit 10
  | `(if $_ then $_ else $_) => return mkNatLit 11
  | `([$_,*]) => return mkNatLit 12
  | `(($_, $_)) => return mkNatLit 13
def ofMacros : List Nat × Nat := ([1 + 1], if True then 0 else 1)
end

section
-- A macro that declines is asked once, and then the elaborator.
attribute [local macro Lean.Parser.Term.typeAscription] declinesOnce
attribute [local term_elab Lean.Parser.Term.typeAscription] ascription
def askedOnce : Nat := (0 : Nat)
end

section
attribute [local macro Lean.Parser.Term.byTactic] seven
def ofBy : Nat := by exact 0
def ofInnerBy : Nat := id (by exact 0)
attribute [local term_elab Lean.Parser.Term.byTactic] ascription
def ofByMacro : Nat := by exact 0
end
def afterBy : Nat := by exact 0

/-- Lets a scope of its own see the elaborator that a command adds. -/
elab "with_ascription " c:command : command => do
  Command.elabCommand (← `(command| section))
  Command.elabCommand (← `(command| attribute [local term_elab $(mkIdent `Lean.Parser.Term.typeAscription)] $(mkIdent ``ascription)))
  Command.elabCommand c
  Command.elabCommand (← `(command| end))
with_ascription def inCommand : Nat := (0 : Nat)
def afterCommand : Nat := (0 : Nat)

def anchor : Nat := 0
/-- What `0` is in a realization for `anchor`, and then outside of it. -/
elab "zeros " a:ident b:ident : command => do
  Command.liftTermElabM do
    let nat := Lean.mkConst ``Nat
    let zero : TermElabM Expr := do instantiateMVars (← withSynthesize <| elabTerm (Syntax.mkNumLit "0") nat)
    let define (name : Name) (value : Expr) := addDecl <| .defnDecl
      { name, levelParams := [], type := nat, value, hints := .abbrev, safety := .safe }
    Meta.realizeConst ``anchor (``anchor ++ a.getId) do define (``anchor ++ a.getId) (← zero.run' {})
    define b.getId (← zero)
section
-- A realization for a declaration doesn't see the scope that asks for it.
attribute [local term_elab num] ascription
zeros realized outside
end

deriving instance TypeName for Name
/-- `0` in a realization for an imported declaration, and then outside of it. -/
elab "zeros_of_import " a:ident b:ident : command => do
  Command.liftTermElabM do
    let nat := Lean.mkConst ``Nat
    let zero : TermElabM Expr := do instantiateMVars (← withSynthesize <| elabTerm (Syntax.mkNumLit "0") nat)
    let define (name : Name) (value : Expr) := addDecl <| .defnDecl
      { name, levelParams := [], type := nat, value, hints := .abbrev, safety := .safe }
    let inside : Name ← Meta.realizeValue ``Nat.add `zero do
      if ← Meta.isDefEq (← zero.run' {}) (mkNatLit 0) then return `zero else return `other
    define a.getId (mkNatLit (if inside == `zero then 0 else 1))
    define b.getId (← zero)
section
attribute [local term_elab num] ascription
zeros_of_import insideImport outsideImport
def afterImport : Nat := 0
end

@[macro Lean.Parser.Term.paren] def global : Macro := fun
  | `((0)) => `(9)
  | _ => Macro.throwUnsupported
def byGlobalMacro : Nat × Nat := ((0), (1))

example : byAttribute = 1 ∧ afterSection = 0 ∧ Rules.byRules = 2 ∧ Rules.innermost = 3 ∧ Rules.outer = 2 ∧ afterNamespace = 0 := by decide
example : byLaterAttribute = 1 ∧ ofMatch = 4 ∧ ofFun 0 = 5 ∧ declined = 0 ∧ ofHole = 6 := by decide
example : ofParen = 7 ∧ ofAscription = 8 ∧ afterMacros = Prod.mk 0 0 ∧ declinedMacro 1 = 2 := by decide
example : askedOnce = 1 ∧ ofBy = 7 ∧ ofInnerBy = 7 ∧ ofByMacro = 7 ∧ afterBy = 0 := by decide
example : anchor.realized = 0 ∧ outside = 1 ∧ insideImport = 0 ∧ outsideImport = 1 ∧ afterImport = 1 := by decide
example : ofMacros = Prod.mk (List.cons 2 []) 0 ∧ inCommand = 1 ∧ afterCommand = 0 ∧ byGlobalMacro = Prod.mk 9 1 := by decide
