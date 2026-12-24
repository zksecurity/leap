import Lean

open Lean

set_option Elab.async false

-- The test harness supplies each kernel's spelling of the temporary family.
run_cmd do
  let aux := `_nested.List_1
  let printed := "_nested.List_1"
  let tree := mkConst `HygTree
  let pi := fun a b => mkForall `x BinderInfo.default a b
  let xs := mkApp (mkConst `List [.zero]) tree
  let succ := mkConst `Nat.succ
  let before := (← getEnv).toKernelEnv
  for (field, isFun) in [(mkApp xs tree, true), (mkApp succ xs, false)] do
    let decl := Declaration.inductDecl [] 0
      [⟨`HygTree, mkSort .one, [⟨`HygTree.node, pi field tree⟩]⟩] false
    let .error ex := before.addDeclCore 0 1000 decl none
      | throwError "expected the kernel to refuse the nested field"
    let (term, expected, message) ← match ex, isFun with
      | .funExpected _ _ term, true =>
        pure (term, mkApp (mkConst aux) tree,
          s!"(kernel) function expected\n  {printed} HygTree")
      | .appTypeMismatch _ _ term _ _, false =>
        pure (term, mkApp succ (mkConst aux),
          s!"(kernel) application type mismatch\n  Nat.succ {printed}\nargument has type\n  Type\nbut function has type\n  Nat → Nat")
      | _, _ => throwError "wrong kernel exception"
    unless term == expected do
      throwError "expected {expected} in exception, got {term}"
    Lean.Elab.Command.liftCoreM do
      let saved ← getEnv
      let failure ← try
        addDecl decl
        pure none
      catch e =>
        pure (some (← e.toMessageData.toString))
      unless failure == some message do
        throwError "unexpected nested diagnostic: {repr failure}"
      if ((← getEnv).toKernelEnv.find? aux).isSome then
        throwError "auxiliary survived rollback"
      setEnv saved
