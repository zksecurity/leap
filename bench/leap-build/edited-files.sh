#!/usr/bin/env bash
# Files that are edited while `leap build` runs, between its plan and their turn: one whose header has other imports by then fails with a
# message that says so, the build goes on with the rest, and the next one builds the file as it is. Any other edit is built as it is then.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=${LEAP:-$repo/leap/target/release/leap-elab}
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} HOME=$work/home LEAN_ELAN
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")"
ln -s "$scratch/deps/leap/$name" "$base"
python3 -B - "$leap" "$work" "$here/root/lean-toolchain" <<'PY'
import os, subprocess, sys
from pathlib import Path

leap, work, toolchain = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]).read_text()
(work / "leap").symlink_to(leap)
bad = []

# While it is built, Trigger puts edits/Edited.lean in the place of Edited.lean, which imports it and so has its turn later.
TRIGGER = '''import Lean
#eval show IO Unit from do
  if let some dir ← IO.getEnv "EDIT_DIR" then
    IO.FS.writeFile (System.FilePath.mk dir / "Edited.lean") (← IO.FS.readFile (System.FilePath.mk dir / "edits/Edited.lean"))
'''

def case(what, before, after, jobs, says=(), then=0, then_says=(), others=("Beside",)):
    """A build in which Edited.lean is `before` when it is planned and `after` when it is built: with `says`, it fails on that file alone and names all of
    it, else it succeeds. The build after it ends with `then` and says `then_says`."""
    at = work / f"p{len(list(work.glob('p*')))}"; (at / "edits").mkdir(parents=True)
    (at / "lean-toolchain").write_text(toolchain)
    (at / "lakefile.toml").write_text('name = "p"\ndefaultTargets = ["Edited", "Beside"]\n' + "".join(f'[[lean_lib]]\nname = "{n}"\n' for n in ("Trigger", "Extra", "Edited", "Beside")))
    # Nothing of one case is in the cache for another.
    (at / "Trigger.lean").write_text(TRIGGER + f"-- {at}\n"); (at / "Extra.lean").write_text(f"module\npublic def extra : Nat := 42 -- {at}\n"); (at / "Beside.lean").write_text(f"import Trigger\ndef beside := 1 -- {at}\n")
    (at / "Edited.lean").write_text(before + f"-- before {at}\n"); (at / "edits/Edited.lean").write_text(after + f"-- after {at}\n")
    def build(**env):
        r = subprocess.run([work / "leap", "build", "-j", str(jobs)], cwd=at, capture_output=True, text=True, env=os.environ | env); return r.returncode, r.stdout + r.stderr
    code, out = build(EDIT_DIR=str(at)); name = f"{what}, -j {jobs}"
    if (code != 0) != bool(says) or not all(s in out for s in says) or "panicked" in out or "ended with signal" in out: bad.append(f"{name}: exit {code}\n{out}")
    if not all(f"Built {m}" in out for m in others): bad.append(f"{name}: the others are not built\n{out}")
    code, out = build()
    if (code != 0) != bool(then) or not all(s in out for s in then_says) or "panicked" in out: bad.append(f"{name}, the next build: exit {code}\n{out}")

CHANGED = "the file's header changed after this build began: "
T, X = "import Trigger\n", "import Extra\n"
LAST = 'open Lean in\n#eval show CoreM Unit from do logInfo m!"the last import: {(← getEnv).header.imports.back!.module}"\n'
for jobs in (1, 2):
    case("an import is added", T, T + X + "#print extra\n", jobs, ["Edited", CHANGED + "it also imports `Extra` now", "Run the build again"], 0, ["Built Edited", "42"])
    case("an import is removed whose name the file still uses", T + X + "#print extra\n", T + "#print extra\n", jobs, [CHANGED + "it no longer imports `Extra`"], 1, ["Unknown constant `extra`"])
    case("one import takes another's place", T + X, T + "import Lean.Data.Json\n", jobs, [CHANGED + "it imports `Lean.Data.Json` now, and no longer `Extra`"])
    case("an edit below the header", T + "def a := 1\n", T + "def a := 2\n#eval a\n", jobs, then_says=["2"])
    case("an edit that breaks the header", T, T + "import\n", jobs, ["Edited.lean:4:0: unexpected end of input"], 1)
    case("a comment among the imports", T + X + "#print extra\n", T + "/- a comment -/\n" + X + "#print extra\n", jobs)
    # Lake takes this for `import all Extra`, which only a `module` can have.
    case("an import whose name begins with a modifier", T, T + "import allExtra\n", jobs, [CHANGED + "it also imports `allExtra` now"], 1, ["cannot use 'public', 'meta', or 'all' without 'module'"])
    # The order is seen by a program that asks for the environment's imports.
    case("the same imports in another order", T + X, X + T + LAST, jobs, [CHANGED + "it imports the same modules in another way now"], then_says=["the last import: Trigger"])
case("the file becomes a module", "import Extra\nimport Lean\n" + T, "module\nimport Extra\nimport Lean\n" + T, 2, [CHANGED + "it imports the same modules in another way now"], then_says=["Built Edited"])
case("a `#lang` line above the imports", T, "#lang lean4\n" + X, 2, [CHANGED + "it imports `Extra` now, and no longer `Trigger`"], 1, ["the file's header is below its `#lang` line, where Lake does not read it: it imports `Extra`"])
# The last module of a build is built in the process that all others are copied from.
case("the only file left", T, T + X, 1, [CHANGED + "it also imports `Extra` now"], others=())

# Files that nobody edits, whose imports are not planned as their text has them for Lake: with a `#lang` line, or with a setup file, whose
# imports take the place of the file's, and whose `isModule` makes the file a module. Both say what stock's `lean` says.
import json
at = work / "alone"; at.mkdir(); (at / "lean-toolchain").write_text(toolchain); (at / "lakefile.toml").write_text('name = "alone"\n')
(at / "Lang.lean").write_text('#lang lean4\nimport Lean\n#check Lean.Name\ndef main : IO Unit := IO.println s!"{(`a : Lean.Name)}"\n')
(at / "Plain.lean").write_text("import OmittedModule\n#check Nat\n")
HEADER = """open Lean
def hidden := 1
#eval show CoreM Unit from do logInfo m!"{(← getEnv).header.isModule} {(← getEnv).header.imports.map (·.module)} {isPrivateName (← resolveGlobalConstNoOverload (mkIdent `hidden))}"
"""
(at / "Replaced.lean").write_text("import OmittedModule\n" + HEADER); (at / "Module.lean").write_text("import Lean\n" + HEADER)
def setup(file, name, is_module, *imports):
    given = {"imports": [{"module": m, "importAll": False, "isExported": True, "isMeta": meta} for m, meta in imports]} if imports else {}
    (at / file).write_text(json.dumps({"name": name, "package": None, "isModule": is_module, "importArts": {}, "dynlibs": [], "plugins": [], "options": {}} | given))
    return ["lean", "--setup", file, f"{name}.lean"]
INIT = [("Init", False), ("Init", True)]
for args, says in ((["lean", "Lang.lean"], "Lean.Name : Type"), (["lean", "--run", "Lang.lean"], "a"), (setup("plain.json", "Plain", False, *INIT), "Nat : Type"),
                   (setup("imports.json", "Replaced", False, *INIT, ("Lean", False)), "false [Init, Init, Lean] false"),
                   (setup("both.json", "Replaced", True, *INIT, ("Lean", False), ("Lean", True)), "true [Init, Init, Lean, Lean] true"),
                   (setup("module.json", "Module", True), "true [Init, Init, Lean] true")):
    r = subprocess.run([work / "leap", "env", *args], cwd=at, capture_output=True, text=True)
    if r.returncode or says not in r.stdout: bad.append(f"{args}: exit {r.returncode}\n{r.stdout}{r.stderr}")
print("\n".join(bad) if bad else "leap-build edited-files: pass"); sys.exit(bool(bad))
PY
