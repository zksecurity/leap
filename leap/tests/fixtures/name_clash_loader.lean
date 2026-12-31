import Lean
open Lean

/-- Loads each of the modules `names`, keeps their environments, and then prints what each environment has of its module. -/
def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let environments ← names.mapM fun name => return (name, ← importModules #[{ module := name.toName }] {})
  for (name, env) in environments do
    let some i := env.getModuleIdx? name.toName | throw <| IO.userError s!"{name} is not in its environment"
    for n in env.header.moduleData[i]!.constNames do
      let info := env.find? n
      let code := (Lean.IR.findEnvDecl env n).map toString
      let owner := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
      IO.println s!"{name}: {n} : {info.map (·.type)} := {info.bind (·.value?)} {code} {owner}"
