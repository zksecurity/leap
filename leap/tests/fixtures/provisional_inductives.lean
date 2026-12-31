import Lean
open Lean

/-! What the environment of a `Kernel.Exception` has of the inductive declaration the kernel refused: the constants it had
installed by then, auxiliary types of nested occurrences among them, as `ConstantInfo`s. -/

inductive Ph (α : Type) (n : Nat) : Type | mk : α → Ph α n

def describe (c : ConstantInfo) : String := match c with
  | .inductInfo v => s!"induct np={v.numParams} ni={v.numIndices} all={v.all} ctors={v.ctors} nested={v.numNested} rec={v.isRec} unsafe={v.isUnsafe} impred={v.isImpredicative} k={v.isK} proj={v.hasProjections} eta={v.hasEta} large={v.hasLargeElim}"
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
      | .unknownConstant .. => "unknownConstant" | .alreadyDeclared .. => "alreadyDeclared" | .other m => s!"other: {m}" | _ => "?"
    let ls := match env? with
      | none => ["no environment"]
      | some env => names.map fun n => s!"  {n}: {(env.find? n).elim "-" describe}"
    modify (· ++ s!"{label}: {kind}\n{"\n".intercalate ls}\n")

abbrev c0 (n : Name) := mkConst n
def tE := c0 `T
def aux := [`_nested.List_1, `_nested.List_1.nil, `_nested.List_1.cons, `_nested.List_2, `_nested.List_2.cons, `_nested.Prod_2, `_nested.Prod_2.mk, `_nested.Prod_2.fst, `_nested.List_1.rec]
def lst (e : Expr) := mkApp (mkConst ``List [.zero]) e
def arr (a b : Expr) := mkForall `x .default a b
def ty : Expr := mkSort .one
def mkInd (name : Name) (type : Expr) (ctors : List Constructor) : InductiveType :=
  { name, type, ctors, isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := false }

def refusals : StateT String CoreM Unit := do
  tryIt "fun-expected nested" (.inductDecl [] 0 [mkInd `T ty [⟨`T.node, arr (mkApp (lst tE) tE) tE⟩]] false) ([`T, `T.node, `T.rec] ++ aux)
  tryIt "fun-expected plain" (.inductDecl [] 0 [mkInd `T ty [⟨`T.a, tE⟩, ⟨`T.node, arr (mkApp tE tE) tE⟩]] false) [`T, `T.a, `T.node, `T.rec]
  tryIt "recursive reflexive then bad" (.inductDecl [] 0 [mkInd `T ty [⟨`T.r, arr (arr (c0 ``Nat) tE) tE⟩, ⟨`T.node, arr (mkApp tE tE) tE⟩]] false) [`T, `T.r, `T.node]
  tryIt "param and index" (.inductDecl [`u] 1 [mkInd `T (arr (mkSort (.succ (.param `u))) (arr (c0 ``Nat) ty)) [⟨`T.node, arr (mkSort (.succ (.param `u))) (arr (mkApp (c0 ``Nat) (c0 ``Nat)) (mkApp2 (mkConst `T [.param `u]) (.bvar 1) (c0 ``Nat.zero)))⟩]] false) [`T, `T.node]
  tryIt "mutual" (.inductDecl [] 0 [mkInd `T ty [⟨`T.a, arr (c0 `U) tE⟩], mkInd `U ty [⟨`U.b, arr (mkApp tE tE) (c0 `U)⟩]] false) [`T, `U, `T.a, `U.b]
  tryIt "unsafe" (.inductDecl [] 0 [mkInd `T ty [⟨`T.node, arr (mkApp tE tE) tE⟩]] true) [`T, `T.node]
  tryIt "two nested, bad last" (.inductDecl [] 0 [mkInd `T ty [⟨`T.node, arr (lst tE) (arr (mkApp2 (mkConst ``Prod [.zero, .zero]) tE tE) (arr (mkApp tE tE) tE))⟩]] false) ([`T, `T.node] ++ aux)
  tryIt "nested of nested" (.inductDecl [] 0 [mkInd `T ty [⟨`T.node, arr (lst (lst tE)) (arr (mkApp tE tE) tE)⟩]] false) ([`T, `T.node, `T.rec] ++ aux)
  tryIt "type former bad" (.inductDecl [] 0 [mkInd `T (mkApp (c0 ``Nat) (c0 ``Nat)) []] false) [`T]
  tryIt "unknown in second" (.inductDecl [] 0 [mkInd `T ty [⟨`T.a, tE⟩], mkInd `U ty [⟨`U.b, arr (c0 `nope) (c0 `U)⟩]] false) [`T, `U, `T.a, `U.b]
  -- fields of a container that become functions into the type
  tryIt "reflexive through a container" (.inductDecl [] 0 [mkInd `T ty [⟨`T.a, arr (mkApp2 (mkConst ``Prod [.zero, .zero]) (arr (c0 ``Nat) tE) (c0 ``Nat)) (arr (mkApp tE tE) tE)⟩]] false) ([`T] ++ aux ++ [`_nested.Prod_1, `_nested.Prod_1.mk])
  tryIt "function to a container" (.inductDecl [] 0 [mkInd `T ty [⟨`T.a, arr (arr (c0 ``Nat) (lst tE)) (arr (mkApp tE tE) tE)⟩]] false) ([`T] ++ aux)
  tryIt "one container, two binder names" (.inductDecl [] 0 [mkInd `T ty [⟨`T.a, arr (lst (mkForall `x .default (c0 ``Nat) tE)) (arr (lst (mkForall `y .implicit (c0 ``Nat) tE)) (arr (mkApp tE tE) tE))⟩]] false) ([`T, `T.a] ++ aux)
  tryIt "index container" (.inductDecl [] 0 [mkInd `T ty [⟨`T.a, arr (mkApp2 (mkConst ``Vector [.zero]) tE (mkRawNatLit 2)) (arr (mkApp tE tE) tE)⟩]] false) ([`T, `_nested.Vector_1, `_nested.Vector_1.mk, `_nested.Array_2, `_nested.Array_2.mk, `_nested.List_3, `_nested.List_3.cons] ++ aux)
  -- refused once the nested types are restored, for an argument of the container
  tryIt "bad argument of a container" (.inductDecl [] 0 [mkInd `T ty [⟨`T.a, arr (mkApp2 (c0 ``Ph) (c0 `U) (mkApp (c0 ``Nat) (c0 ``Nat))) tE⟩], mkInd `U ty [⟨`U.a, arr tE (c0 `U)⟩]] false) [`T, `U, `_nested.Ph_1]

run_cmd
  let (_, text) ← Elab.Command.liftCoreM (refusals.run "")
  logInfo m!"BEGIN\n{text}END"
