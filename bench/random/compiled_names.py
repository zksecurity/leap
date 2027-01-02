"""What Lean code sees of the names in the compiled code of a module's imports: the list that an import has of those without a declaration
(`ModuleData.extraConstNames`), and which import a name is of (`getModuleIdxFor?`). Each file imports some modules of Lean's own, one plainly, one with its
code, one with all of it, and asks in the module's own view and the exported one. An import shows all names of its code only where the code is loaded."""
import json
import os
from pathlib import Path
from random import Random

COMPONENT = "imports' compiled names"

REPO = Path(__file__).resolve().parents[2]
NAME = (REPO / 'leap/lean-meta/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
LIBRARY = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan')) / 'toolchains' / NAME / 'lib/lean'
IMPORTS = ['import', 'import', 'import', 'public import', 'meta import', 'import all', 'public meta import']
SUFFIXES = ['', '._boxed', '._boxed', '._redArg', '._redArg._boxed', '._lam_0', '._lam_0._boxed', '._lam_1', '._closed_0', '.match_1', '._unsafe_rec']

PRELUDE = '''open Lean Elab Command
META def shown (env : Environment) (n : Name) : String :=
  let imported := if env.isImportedConst n then "imported" else "not imported"
  match env.getModuleIdxFor? n with
  | some i => s!"{n} of {env.header.moduleNames[i.toNat]!}, {imported}"
  | none => s!"{n} of none, {imported}"
local elab "#names " m:ident : command => do
  let env ← getEnv
  let some i := env.getModuleIdx? m.getId | logInfo m!"{m.getId} isn't imported"
  let data := env.header.moduleData[i.toNat]!
  let names := data.extraConstNames
  let found := names.filter fun n => data.extraConstTrie?.any fun tree => (tree.find? n).isSome
  logInfo <| "\\n".intercalate <| s!"{m.getId}: {names.size} names, {found.size} in the tree, {hash names}" :: (names.toList.take 50).map toString
local elab "#owners " m:ident ns:str* : command => do
  let names := ns.toList.map fun (n : TSyntax `str) =>
    let n := n.getString
    if n.startsWith "private " then mkPrivateNameCore m.getId (n.drop 8).toName else n.toName
  for exporting in [false, true] do
    let env := (← getEnv).setExporting exporting
    logInfo <| "\\n".intercalate <| s!"exporting {exporting}" :: names.map (shown env)'''


def modules() -> list[str]:
    return sorted('.'.join(p.relative_to(LIBRARY).with_suffix('').parts) for top in ('Init', 'Std', 'Lean') for p in (LIBRARY / top).rglob('*.ilean'))


def code(module: str) -> list[str]:
    """The declarations of a module, a private one as `private NAME`."""
    found = json.loads((LIBRARY / (module.replace('.', '/') + '.ilean')).read_text())['decls']
    return sorted(name.replace(f'_private.{module}.0.', 'private ', 1) for name in found if '«' not in name and '"' not in name)


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    every = modules()
    imported = r.sample(every, 6)
    # A file outside the module system has everything of its imports.
    if r.random() < .8:
        head = ['module', 'public meta import Lean.Elab.Command', *(f'{r.choice(IMPORTS)} {m}' for m in imported)]
        prelude = PRELUDE.replace('META ', 'meta ')
    else:
        head = ['import Lean.Elab.Command', *(f'import {m}' for m in imported)]
        prelude = PRELUDE.replace('META ', '')
    # Most modules that a file has come from its imports' imports.
    asked = imported + r.sample(every, 40)
    named = {m: code(m) for m in asked}

    def declaration() -> str:
        m = r.choice(asked if r.random() < .5 else imported)
        if r.random() < .3 or not named[m]:
            return f'#names {m}'
        return f'#owners {m} ' + ' '.join(f'"{r.choice(named[m])}{r.choice(SUFFIXES)}"' for _ in range(8))

    return '\n'.join([*head, prelude]), [declaration() for _ in range(n)]
