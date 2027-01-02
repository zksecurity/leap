module

public meta import Lean.Elab.Command

/-! What an importer can read besides declarations: an extension of the project's own, whose entries have a hidden name and look like one
of Lean's terms, marks in a term, the names of its hidden binders, and the names in a module's compiled code. -/

public meta section

namespace Observed

inductive Entry where
  | a | b | c | d | e | f
  | key (name : Lean.Name) (x y : Nat)

initialize entries : Lean.SimplePersistentEnvExtension Entry (Array Entry) ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

elab "store_key " k:num : command =>
  Lean.modifyEnv (entries.addEntry · (.key (Lean.addMacroScope `Observed `x k.getNat) 1 2))

elab "stored_key " k:num : term => do
  let name := Lean.addMacroScope `Observed `x k.getNat
  let found := (entries.getState (← Lean.getEnv)).any fun | .key n _ _ => n == name | _ => false
  return Lean.mkNatLit (if found then 1 else 0)

/-- `17`, marked. -/
elab "marked" : term => return Lean.mkAnnotation `observed.mark (Lean.mkNatLit 17)

elab "is_marked " n:ident : term => do
  let info ← Lean.getConstInfo (← Lean.resolveGlobalConstNoOverload n)
  return Lean.mkNatLit (if info.value?.any (·.isMData) then 1 else 0)

/-- `fun x✝ x✝ => 0`, the binders' names hidden with these two numbers. -/
elab "hidden_binders " k:num l:num : term =>
  let nat := Lean.mkConst ``Nat
  let binder (k : Lean.TSyntax `num) (body : Lean.Expr) := Lean.mkLambda (Lean.addMacroScope `Observed `x k.getNat) .default nat body
  return binder k (binder l (Lean.mkNatLit 0))

elab "same_binders " n:ident : term => do
  let info ← Lean.getConstInfo (← Lean.resolveGlobalConstNoOverload n)
  let some (.lam x _ (.lam y ..) _) := info.value? | Lean.throwError "no two binders"
  return Lean.mkNatLit (if x == y then 1 else 0)

/-- Whether the compiled names of a module that no declaration has are those of these definitions' `_boxed`, in this order. -/
elab "boxed_names " mod:ident names:ident* : term => do
  let env ← Lean.getEnv
  let some i := env.getModuleIdx? mod.getId | Lean.throwError "no module {mod}"
  let names ← names.mapM fun n => return (← Lean.resolveGlobalConstNoOverload n).str "_boxed"
  return Lean.mkNatLit (if env.header.moduleData[i.toNat]!.extraConstNames == names then 1 else 0)

/-- Whether a private definition of a module is known to be of it. -/
elab "knows_private " mod:ident n:ident : term => do
  let found := (← Lean.getEnv).getModuleIdxFor? (Lean.mkPrivateNameCore mod.getId n.getId)
  return Lean.mkNatLit (if found.isSome then 1 else 0)

/-- Fails unless `name` is known to be of the module `own` in the view of the file itself, and of `exported` in the exported one. -/
def expect_module (name : Lean.Name) (own exported : Option Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  for (exporting, expected) in [(false, own), (true, exported)] do
    let env := (← Lean.getEnv).setExporting exporting
    let found := (env.getModuleIdxFor? name).map (env.header.moduleNames[·.toNat]!)
    unless found == expected && env.isImportedConst name == expected.isSome do
      Lean.throwError "{repr name}, exporting {exporting}: of {found}, not {expected}; imported: {env.isImportedConst name}"

/-- Fails unless the tree of the names in `mod`'s compiled code has `name`, or hasn't it if `has` is false. -/
def expect_tree (mod name : Lean.Name) (has : Bool) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let some i := env.getModuleIdx? mod | Lean.throwError "no module {mod}"
  let some tree := env.header.moduleData[i.toNat]!.extraConstTrie? | Lean.throwError "{mod} has no tree of its compiled names"
  unless (tree.find? name).isSome == has do Lean.throwError "{name} in the tree of {mod}: {!has}"

initialize freshNames : IO.Ref (Array Lean.Name) ← IO.mkRef #[]

syntax (name := freshName) "fresh_name " ident : attr

/-- Fails if the hidden name it is given was given before, or is that of the definition's first binder. -/
initialize Lean.registerBuiltinAttribute {
  name := `freshName
  descr := "a name that nothing else has"
  add := fun decl stx _ => do
    let name := stx[1].getId
    let binder := match (← Lean.getConstInfo decl).value? with | some (.lam x ..) => x | _ => .anonymous
    if (← freshNames.get).contains name || name == binder then Lean.throwError m!"the name {repr name} is not fresh"
    freshNames.modify (·.push name)
}

macro "fresh" : attr => `(attr| fresh_name x)

macro "fresh_binder" : term => `(fun (x : Nat) => x)

end Observed
