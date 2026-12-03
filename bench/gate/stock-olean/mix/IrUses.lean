import Lean
open Lean

/-- `lake env lean --run IrUses.lean MOD DECL…`: the functions the compiled code of each `DECL` of stock's build of
`MOD` calls (`IR.collectUsedDecls`), through the functions the compiler made for it (named under it), a line each. -/
unsafe def main (args : List String) : IO Unit := do
  let mod :: decls := args | throw <| IO.userError "usage: IrUses.lean MOD DECL…"
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := true)
  for d in decls do
    let root := d.toName
    let mut todo := #[root]
    let mut seen : NameSet := {}
    let mut out : Array Name := #[]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some decl := IR.findEnvDecl env n | throw <| IO.userError s!"no IR of {n}"
      for u in IR.collectUsedDecls env [decl] do
        if root.isPrefixOf u then todo := todo.push u
        else if !out.contains u then out := out.push u
    IO.println s!"{d}: {out}"
