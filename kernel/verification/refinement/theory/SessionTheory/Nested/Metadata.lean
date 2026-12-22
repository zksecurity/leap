module

public import Lean.Data.KVMap

/-!
# Metadata comparison in nested syntax

The comparison key records the map in entry order. Syntax values retain identifier
spellings and resolutions, but source locations do not participate in structural equality.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested

inductive Resolution where
  | namespace (ns : Lean.Name)
  | decl (name : Lean.Name) (fields : List String)
deriving DecidableEq

def resolution : Lean.Syntax.Preresolved → Resolution
  | .namespace ns => .namespace ns
  | .decl n fs => .decl n fs

inductive SyntaxToken where
  | missing
  | node (kind : Lean.Name) (arity : Nat)
  | atom (val : String)
  | ident (raw : String) (name : Lean.Name) (pre : List Resolution)
deriving DecidableEq

/-- A prefix encoding with the arity of each node, using the fields compared by `Lean.Syntax.structEq`. -/
def syntaxKey : Lean.Syntax → List SyntaxToken
  | .missing => [.missing]
  | .atom _ v => [.atom v]
  | .ident _ raw n pre => [.ident raw.toString n (pre.map resolution)]
  | .node _ k args => .node k args.size :: args.toList.attach.flatMap fun a => syntaxKey a.val
termination_by t => sizeOf t
decreasing_by
  have := Array.sizeOf_lt_of_mem (show a.val ∈ args by simpa using a.property)
  simp at *
  omega

inductive MetadataValue where
  | ofString (s : String)
  | ofBool (b : Bool)
  | ofName (n : Lean.Name)
  | ofNat (n : Nat)
  | ofInt (n : Int)
  | ofSyntax (key : List SyntaxToken)
deriving DecidableEq

def metadataValue : Lean.DataValue → MetadataValue
  | .ofString s => .ofString s
  | .ofBool b => .ofBool b
  | .ofName n => .ofName n
  | .ofNat n => .ofNat n
  | .ofInt i => .ofInt i
  | .ofSyntax stx => .ofSyntax (syntaxKey stx)

/-- The export reader supplies an empty map, retaining the wrapper itself. -/
def metadataKey (m : Lean.KVMap) : List (Lean.Name × MetadataValue) :=
  m.entries.map fun (name, value) => (name, metadataValue value)

end Leap.SessionTheory.Nested
