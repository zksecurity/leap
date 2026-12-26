import Lean
open Lean

/-! The refusal of an inductive declaration with a taken name: stock meets it where it would add the name, after what else is
wrong before that, and the exception's environment has the constants added by then. -/

def describe (c : ConstantInfo) : String := match c with
  | .inductInfo v => s!"induct np={v.numParams} ni={v.numIndices} all={v.all} ctors={v.ctors} nested={v.numNested} rec={v.isRec} refl={v.isReflexive} unsafe={v.isUnsafe}"
  | .ctorInfo v => s!"ctor of={v.induct} cidx={v.cidx} np={v.numParams} nf={v.numFields} unsafe={v.isUnsafe}"
  | .recInfo v => s!"rec all={v.all} np={v.numParams} ni={v.numIndices} nm={v.numMotives} nmin={v.numMinors} k={v.k} rules={v.rules.map (·.ctor)}"
  | .axiomInfo v => s!"axiom unsafe={v.isUnsafe}"
  | _ => "other"

def tryIt (label : String) (decl : Declaration) (names : List Name) : StateT String CoreM Unit := do
  match (← getEnv).toKernelEnv.addDeclCore 0 1000 decl none with
  | .ok _ => modify (· ++ s!"{label}: accepted\n")
  | .error ex =>
    let env? : Option Kernel.Environment := match ex with
      | .funExpected env _ _ | .typeExpected env _ _ | .appTypeMismatch env _ _ _ _ | .unknownConstant env _
      | .alreadyDeclared env _ | .declTypeMismatch env _ _ | .declHasMVars env _ _ | .declHasFVars env _ _
      | .letTypeMismatch env _ _ _ _ | .invalidProj env _ _ | .thmTypeIsNotProp env _ _ => some env
      | _ => none
    let kind := match ex with
      | .funExpected .. => "funExpected" | .typeExpected .. => "typeExpected" | .appTypeMismatch .. => "appTypeMismatch"
      | .unknownConstant .. => "unknownConstant" | .alreadyDeclared _ n => s!"alreadyDeclared {n}" | .other m => s!"other: {m}" | _ => "?"
    let ls := match env? with
      | none => ["no environment"]
      | some env => names.filterMap fun n => (env.find? n).map fun c => s!"  {n}: {describe c}"
    modify (· ++ s!"{label}: {kind}\n{"\n".intercalate ls}\n")

abbrev c0 (n : Name) := mkConst n
def arr (a b : Expr) := mkForall `x .default a b
def lst (e : Expr) := mkApp (mkConst ``List [.zero]) e
def ty : Expr := mkSort .one
def bad : Expr := mkApp (c0 ``Nat) (c0 ``Nat)
def tT := c0 `T
def tU := c0 `U
def all : List Name := [`T, `T.a, `T.b, `T.rec, `T.rec_1, `T.rec_2, `U, `U.b, `U.rec, `TakenNested, `TakenNested.rec, `_nested.List_1, `_nested.List_1.cons, `_nested.List_1.rec]
def ind (label : String) (types : List InductiveType) (nparams := 0) (lparams : List Name := []) : StateT String CoreM Unit :=
  tryIt label (.inductDecl lparams nparams types false) all

def Taken.rec : Nat := 0
def TakenNested.rec_1 : Nat := 0
def TakenNested.rec_2 : Nat := 0
private def hidden : Nat := 0

def refusals : StateT String CoreM Unit := do
  ind "type" [⟨``Nat, ty, []⟩]
  ind "type, after a bad one" [⟨`T, bad, []⟩, ⟨``Nat, ty, []⟩]
  ind "type, before a bad one" [⟨``Nat, bad, []⟩, ⟨`T, bad, []⟩]
  ind "type, with a bad constructor" [⟨``Nat, ty, [⟨`T.a, arr bad (c0 ``Nat)⟩]⟩]
  ind "second type" [⟨`T, ty, [⟨`T.a, tT⟩]⟩, ⟨``Nat, ty, []⟩]
  ind "type with parameters" [⟨``Nat, arr bad ty, []⟩] (nparams := 1)
  ind "type with too few parameters" [⟨``Nat, ty, []⟩] (nparams := 1)
  ind "type, repeated universe" [⟨``Nat, ty, []⟩] (lparams := [`u, `u])
  ind "type, wrong occurrence" [⟨``Nat, arr ty ty, [⟨`T.a, mkApp (c0 ``Nat) (c0 ``Bool)⟩]⟩] (nparams := 1)
  ind "recursor" [⟨`Taken, ty, [⟨`T.a, c0 `Taken⟩]⟩]
  ind "recursor of the second type" [⟨`T, ty, []⟩, ⟨`Taken, ty, [⟨`T.a, c0 `Taken⟩]⟩]
  ind "type twice" [⟨`T, ty, [⟨`T.a, tT⟩]⟩, ⟨`T, ty, [⟨`T.b, tT⟩]⟩]
  ind "type twice, one bad" [⟨`T, ty, [⟨`T.a, tT⟩]⟩, ⟨`T, bad, [⟨`T.b, tT⟩]⟩]
  ind "type twice, bad constructor" [⟨`T, ty, [⟨`T.a, arr bad tT⟩]⟩, ⟨`T, ty, [⟨`T.b, tT⟩]⟩]
  ind "type as another's recursor" [⟨`T, ty, []⟩, ⟨`T.rec, ty, []⟩]
  ind "constructor" [⟨`T, ty, [⟨`T.a, tT⟩, ⟨``Nat.zero, tT⟩]⟩]
  ind "constructor, before a bad type" [⟨`T, ty, [⟨``Nat.zero, tT⟩]⟩, ⟨`U, bad, []⟩]
  ind "constructor, after a bad one" [⟨`T, ty, [⟨`T.a, arr bad tT⟩, ⟨``Nat.zero, tT⟩]⟩]
  ind "constructor, itself bad" [⟨`T, ty, [⟨``Nat.zero, arr bad tT⟩]⟩]
  ind "constructor, before a bad one" [⟨`T, ty, [⟨``Nat.zero, tT⟩, ⟨`T.a, arr bad tT⟩]⟩]
  ind "constructor, not positive" [⟨`T, ty, [⟨`T.a, arr (arr tT (c0 ``Nat)) tT⟩, ⟨``Nat.zero, tT⟩]⟩]
  ind "constructor, before one that is not positive" [⟨`T, ty, [⟨``Nat.zero, tT⟩, ⟨`T.a, arr (arr tT (c0 ``Nat)) tT⟩]⟩]
  ind "constructor as its type" [⟨`T, ty, [⟨`T, tT⟩]⟩]
  ind "constructor as another type" [⟨`T, ty, [⟨`T.a, tT⟩, ⟨`U, tT⟩]⟩, ⟨`U, ty, []⟩]
  ind "constructor as another type's recursor" [⟨`T, ty, [⟨`T.a, tT⟩]⟩, ⟨`U, ty, [⟨`T.rec, tU⟩]⟩]
  ind "constructor, after one that uses the constant" [⟨`T, ty, [⟨`T.a, arr (mkApp (mkConst ``Fin) (c0 ``Nat.zero)) tT⟩, ⟨``Nat.zero, tT⟩]⟩]
  ind "constructor, after one that uses its own constructor" [⟨`T, ty, [⟨`T.a, arr (mkApp (mkConst ``Fin) (c0 `T.b)) tT⟩, ⟨`T.b, tT⟩, ⟨``Nat.zero, tT⟩]⟩]
  ind "constructor with parameters" [⟨`T, arr ty ty, [⟨``Nat.zero, arr (c0 ``Nat) (mkApp tT (.bvar 0))⟩]⟩] (nparams := 1)
  ind "constructor before one with other parameters" [⟨`T, arr ty ty, [⟨``Nat.zero, arr ty (mkApp tT (.bvar 0))⟩, ⟨`T.a, arr (c0 ``Nat) (mkApp tT (.bvar 0))⟩]⟩] (nparams := 1)
  ind "constructor, nested types" [⟨`T, ty, [⟨`T.a, arr (lst tT) tT⟩, ⟨``Nat.zero, tT⟩]⟩]
  ind "constructor twice" [⟨`T, ty, [⟨`T.a, tT⟩, ⟨`T.a, tT⟩]⟩]
  ind "constructor twice and taken" [⟨`T, ty, [⟨``Nat.zero, tT⟩, ⟨``Nat.zero, tT⟩]⟩]
  ind "constructor twice after a taken one" [⟨`T, ty, [⟨``Nat.zero, tT⟩, ⟨`T.a, tT⟩, ⟨`T.a, tT⟩]⟩]
  ind "constructor twice, before a bad one" [⟨`T, ty, [⟨`T.a, tT⟩, ⟨`T.a, tT⟩, ⟨`T.b, arr bad tT⟩]⟩]
  ind "constructor of two types" [⟨`T, ty, [⟨`T.b, tT⟩, ⟨`T.a, tT⟩]⟩, ⟨`U, ty, [⟨`T.a, tU⟩, ⟨`U.b, tU⟩]⟩]
  ind "constructor of two types, before a bad one" [⟨`T, ty, [⟨`T.a, tT⟩]⟩, ⟨`U, ty, [⟨`T.a, tU⟩, ⟨`U.b, arr bad tU⟩]⟩]
  ind "constructor of two types, nested types" [⟨`T, ty, [⟨`T.b, arr (lst tT) tT⟩, ⟨`T.a, tT⟩]⟩, ⟨`U, ty, [⟨`T.a, tU⟩]⟩]
  ind "constructor as the recursor" [⟨`T, ty, [⟨`T.a, tT⟩, ⟨`T.rec, arr tT tT⟩]⟩]
  ind "constructor as the second recursor" [⟨`T, ty, [⟨`T.a, arr tU tT⟩, ⟨`U.rec, tT⟩]⟩, ⟨`U, ty, [⟨`U.b, tU⟩]⟩]
  ind "constructor as the recursor, with a bad one" [⟨`T, ty, [⟨`T.rec, tT⟩, ⟨`T.a, arr bad tT⟩]⟩]
  ind "nested recursor" [⟨`TakenNested, ty, [⟨`T.a, arr (lst (c0 `TakenNested)) (c0 `TakenNested)⟩]⟩]
  ind "constructor as a nested recursor" [⟨`T, ty, [⟨`T.a, arr (lst (lst tT)) tT⟩, ⟨`T.rec_2, tT⟩]⟩]
  ind "nested recursor, with a bad argument of a container" [⟨`TakenNested, ty, [⟨`T.a, arr (mkApp2 (mkConst ``Sum [.zero, .zero]) (c0 `TakenNested) bad) (c0 `TakenNested)⟩]⟩]
  ind "bad parameter of a constructor" [⟨`T, arr ty ty, [⟨`T.a, arr (c0 ``Nat.zero) (mkApp tT (.bvar 0))⟩]⟩] (nparams := 1)
  ind "unknown parameter of a constructor" [⟨`T, arr ty ty, [⟨`T.b, arr ty (mkApp tT (.bvar 0))⟩, ⟨`T.a, arr (c0 `nope) (mkApp tT (.bvar 0))⟩]⟩] (nparams := 1)

run_cmd
  let (_, text) ← Elab.Command.liftCoreM (refusals.run "")
  logInfo m!"BEGIN TAKEN\n{text}END TAKEN"

-- The refused declarations left nothing behind.
inductive T | a | b
inductive U | b : T → U
#print axioms U.rec
example : U.rec (motive := fun _ => Nat) (fun _ => 1) (.b .a) = 1 := rfl
