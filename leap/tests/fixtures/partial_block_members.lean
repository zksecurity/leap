import Lean
open Lean Elab Command

/-! A partial definition's `all` may name a declaration that isn't partial. The kernel doesn't check the bodies of a
partial block, so that declaration must be checked on its own: here its body doesn't have its type. -/

def definition (name : Name) (type value : Expr) (safety : DefinitionSafety) (all : List Name) : DefinitionVal :=
  { name, levelParams := [], type, value, hints := .opaque, safety, all }
def nat := mkConst ``Nat
def wrong (name : Name) : DefinitionVal := definition name (mkConst ``False) (mkConst ``True.intro) .safe [name]

-- One after the other in one command.
/--
error: (kernel) declaration type mismatch, 'S1' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_cmd liftCoreM do
  addDecl <| .defnDecl (definition `P1 nat (mkNatLit 0) .partial [`P1, `S1])
  addDecl <| .defnDecl (wrong `S1)
/-- info: 'S1' depends on axioms: [S1] -/
#guard_msgs in
#print axioms S1

-- Checked before the call returns.
/--
error: (kernel) declaration type mismatch, 'S2' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
set_option Elab.async false in
run_cmd liftCoreM do
  addDecl <| .defnDecl (definition `P2 nat (mkNatLit 0) .partial [`P2, `S2])
  addDecl <| .defnDecl (wrong `S2)
/-- info: 'S2' depends on axioms: [S2] -/
#guard_msgs in
#print axioms S2

-- The other order.
/--
error: (kernel) declaration type mismatch, 'S3' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_cmd liftCoreM do
  addDecl <| .defnDecl (wrong `S3)
  addDecl <| .defnDecl (definition `P3 nat (mkNatLit 0) .partial [`P3, `S3])
/-- info: 'S3' depends on axioms: [S3] -/
#guard_msgs in
#print axioms S3

-- A theorem.
/--
error: (kernel) declaration type mismatch, 'S4' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_cmd liftCoreM do
  addDecl <| .defnDecl (definition `P4 nat (mkNatLit 0) .partial [`P4, `S4])
  addDecl <| .thmDecl { name := `S4, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
/-- info: 'S4' depends on axioms: [S4] -/
#guard_msgs in
#print axioms S4

-- An opaque constant: refused too, and then an axiom.
#guard_msgs (drop error) in
run_cmd liftCoreM do
  addDecl <| .defnDecl (definition `P5 nat (mkNatLit 0) .partial [`P5, `S5])
  addDecl <| .opaqueDecl { name := `S5, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro, isUnsafe := false }
/-- info: 'S5' depends on axioms: [S5, sorryAx] -/
#guard_msgs in
#print axioms S5

-- A mutual partial block that names it.
/--
error: (kernel) declaration type mismatch, 'S6' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_cmd liftCoreM do
  addDecl <| .mutualDefnDecl [definition `P6 nat (mkConst `Q6) .partial [`P6, `Q6, `S6], definition `Q6 nat (mkConst `P6) .partial [`P6, `Q6, `S6]]
  addDecl <| .defnDecl (wrong `S6)
/-- info: 'S6' depends on axioms: [S6] -/
#guard_msgs in
#print axioms S6

-- Through another partial definition.
/--
error: (kernel) declaration type mismatch, 'S7' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_cmd liftCoreM do
  addDecl <| .defnDecl (definition `P7 nat (mkNatLit 0) .partial [`P7, `Q7])
  addDecl <| .defnDecl (definition `Q7 nat (mkNatLit 0) .partial [`Q7, `S7])
  addDecl <| .defnDecl (wrong `S7)
/-- info: 'S7' depends on axioms: [S7] -/
#guard_msgs in
#print axioms S7

-- A block of both.
/-- error: (kernel) invalid mutual definition, declarations must have the same safety annotation -/
#guard_msgs in
run_cmd liftCoreM do
  addDecl <| .mutualDefnDecl [definition `P8 nat (mkNatLit 0) .partial [`P8, `S8], wrong `S8]

-- An unsafe definition.
/--
error: (kernel) declaration type mismatch, 'S9' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_cmd liftCoreM do
  addDecl <| .defnDecl (definition `P9 nat (mkNatLit 0) .unsafe [`P9, `S9])
  addDecl <| .defnDecl (wrong `S9)
/-- info: 'S9' depends on axioms: [S9] -/
#guard_msgs in
#print axioms S9

-- The members of a block that name each other may list it differently.
#guard_msgs in
run_cmd liftCoreM do
  addDecl <| .mutualDefnDecl [definition `P10 nat (mkConst `Q10) .partial [`P10, `Q10], definition `Q10 nat (mkConst `P10) .partial [`Q10, `P10]]
  addDecl <| .mutualDefnDecl [definition `P11 nat (mkConst `Q11) .partial [`P11, `Q11], definition `Q11 nat (mkConst `P11) .partial [`Q11]]
#guard_msgs in
set_option Elab.async false in
run_cmd liftCoreM do
  addDecl <| .mutualDefnDecl [definition `P12 nat (mkConst `Q12) .partial [`P12, `Q12], definition `Q12 nat (mkConst `P12) .partial [`Q12, `P12]]

-- A member that is right is accepted, and a theorem can use it.
run_cmd liftCoreM do
  addDecl <| .defnDecl (definition `P nat (mkNatLit 0) .partial [`P, `S])
  addDecl <| .defnDecl (definition `S (mkConst ``True) (mkConst ``True.intro) .safe [`S])
theorem usesS : True := S
/-- info: 'usesS' does not depend on any axioms -/
#guard_msgs in
#print axioms usesS
