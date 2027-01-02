import Lean.Elab.Command
import Lean.Meta.Eval
open Lean Meta Elab Command

/-! Lean's environments are values. Declarations of one name that Lean code makes in several of them, the module's and the one right after import (`Environment.importEnv?`), are different constants: in each environment `Meta` and the compiler use the one it has, also when they come back to it. `evalExpr` evaluates a term of imported constants in the environment after import, under a name that a saved context gives every time. -/

abbrev first := `several.first
abbrev second := `several.second

def definition (name : Name) (type value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

def text (value : Expr) : MetaM Expr := do
  let type ← inferType value
  let inst ← synthInstance (← mkAppM ``Repr #[type])
  mkAppOptM ``reprStr #[some type, some inst, some value]

/-- What `second`'s code gives in the current environment. -/
unsafe def evaluated : MetaM String := withoutModifyingEnv do
  addAndCompile (definition `several.shown (mkConst ``String) (← text (mkConst second)))
  evalConst String `several.shown

/-- What the current environment's constants are. -/
def described : MetaM MessageData := do
  let c := mkConst first
  return m!"{← inferType c} {← whnfD (mkConst second)} {← isDefEq c (mkNatLit 5)} {← isDefEq c (mkStrLit "s")}"

unsafe def checkIn (env : Environment) (compile : Bool) (type value : Expr) : MetaM Unit := withEnv env do
  if compile then
    compileDecl (definition first type value)
    compileDecl (definition second type (mkConst first))
  let t ← evaluated
  unless t == (if type.isConstOf ``Nat then "5" else "\"s\"") do
    throwError "{type}: the code gives {t}"

/-- An environment with `first := value` and `second := first`. -/
def declare (compile : Bool) (type value : Expr) : MetaM Environment := do
  for d in [definition first type value, definition second type (mkConst first)] do
    if compile then addAndCompile d else addDecl d
  getEnv

/-- Declares the names as a string in the module's environment and as a number in `other`, and uses both in turn. With
`late`, the declarations are compiled when they are used. -/
unsafe def checkBoth (other : Environment → Environment) (late : Bool) : MetaM Unit := do
  let (nat, str) := (mkConst ``Nat, mkConst ``String)
  let (five, s) := (mkNatLit 5, mkStrLit "s")
  let before ← getEnv
  let strings ← withoutModifyingEnv (declare (!late) str s)
  checkIn strings late str s
  let numbers ← withoutModifyingEnv do setEnv (other before); declare (!late) nat five
  checkIn numbers late nat five
  checkIn strings late str s
  checkIn numbers late nat five

#eval checkBoth id (late := false)
#eval checkBoth id (late := true)
#eval checkBoth (fun env => env.importEnv?.getD env) (late := false)
#eval checkBoth (fun env => env.importEnv?.getD env) (late := true)

/-- info: [String "s" false true, Nat 5 true false, String "s" false true] -/
#guard_msgs in
#eval show MetaM Unit from do
  let (nat, str) := (mkConst ``Nat, mkConst ``String)
  let strings ← withoutModifyingEnv (declare false str (mkStrLit "s"))
  let numbers ← withoutModifyingEnv (declare false nat (mkNatLit 5))
  logInfo m!"{[← withEnv strings described, ← withEnv numbers described, ← withEnv strings described]}"

/-! Evaluations in a saved context, which starts with the same name generator every time. -/

inductive Colour where | red | green deriving Repr

unsafe def evaluate (value : Expr) : MetaM String := do evalExpr String (mkConst ``String) (← text value)

/-- info: [Colour.red, 3, Colour.green, 4, "s", Colour.red] -/
#guard_msgs in
#eval show MetaM Unit from do
  let saved : ContextInfo := { ← CommandContextInfo.save with }
  let terms := [mkConst ``Colour.red, mkNatLit 3, mkConst ``Colour.green, mkNatLit 4, mkStrLit "s", mkConst ``Colour.red]
  logInfo m!"{← terms.mapM fun t => saved.runMetaM {} (unsafe evaluate t)}"
