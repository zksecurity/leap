import Lean

open Lean

def T.rec : Nat := 7
def Tree.rec_1 : Nat := 9

-- The generated declarations collide with visible definitions, even though
-- those definitions need distinct keys when checked in unrelated modules.
run_cmd do
  let before := (← getEnv).toKernelEnv
  for (family, child) in [(`T, `T.rec), (`Tree, `Tree.rec_1)] do
    let ty := mkConst family
    let ctor := if family == `T then ty else
      mkForall `xs .default (mkApp (mkConst `List [.zero]) ty) ty
    let decl := Declaration.inductDecl [] 0
      [⟨family, mkSort .one, [⟨family ++ `mk, ctor⟩]⟩] false
    match before.addDeclCore 0 1000 decl none with
    | .error (.alreadyDeclared _ name) =>
      unless name == child do throwError "expected {child}, got {name}"
    | _ => throwError "expected a duplicate declaration error for {child}"

example : T.rec + 2 = Tree.rec_1 := rfl
