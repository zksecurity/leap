#!/usr/bin/env bash
# A root that only imports waits for the kernel after an edit: it has no artifact and is in no set, a build with nothing
# changed has nothing to do, and what first needs the root gets it as a build that never waited makes it. Imports that the
# kernel refuses together are refused in the build itself, with the same error.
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
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
for arm in waits fresh; do
  base=$work/$arm/home/.cache/leap/toolchains/$LEAN_ELAN
  mkdir -p "$(dirname "$base")" "$work/$arm/proj/Proj"
  ln -s "$scratch/deps/leap/$name" "$base"
  cp "$here/root/lean-toolchain" "$work/$arm/proj/lean-toolchain"
done
python3 -B - "$leap" "$work" <<'PY'
import json, os, shutil, subprocess, sys
from pathlib import Path

leap, work = sys.argv[1], Path(sys.argv[2])
proj = work / "waits/proj"
modules = [f"M{i}" for i in range(12)]
(proj / "lakefile.toml").write_text("""name = "proj"
defaultTargets = ["Proj", "Other"]
[[lean_lib]]
name = "Proj"
[[lean_lib]]
name = "Other"
[[lean_lib]]
name = "Above"
[[lean_exe]]
name = "app"
root = "Proj"
""")
(proj / "Other.lean").write_text("import Proj.M1\ntheorem other : 1 = 1 := rfl\n")
(proj / "Above.lean").write_text("import Other\ntheorem above : 1 = 1 := other\n")
(proj / "Proj.lean").write_text("-- Only imports.\n" + "".join(f"import Proj.{m}\n" for m in modules))
source = {m: f"theorem {m}.t : {i} + 0 = {i} := rfl\n" for i, m in enumerate(modules)}
source["M0"] += 'def main : IO Unit := IO.println "ran"\n'
# The same lemma twice, as generated ones are: either stands for the other.
for m in ("M3", "M4"): source[m] += "theorem same (n : Nat) : n + 0 = n := rfl\n"
def write(m, text): source[m] = text; (proj / f"Proj/{m}.lean").write_text(text)
for m in modules: write(m, source[m])

def run(where, *args, options=("--no-cache", "--offline", "-j", "2")):
    done = subprocess.run(["leap", *args, *options], executable=leap, cwd=where / "proj", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        env={**os.environ, "HOME": str(where / "home")}, timeout=300)
    return done.returncode, done.stdout

def build(expected=0):
    code, out = run(work / "waits", "build")
    assert code == expected, out
    rows = [json.loads(line) for line in (proj / ".lake/leap/build/status.jsonl").read_text().splitlines()]
    return {row["module"]: row for row in rows}, out

def in_set(where): return dict(line.rsplit(" ", 1) for line in (where / "proj/.lake/leap/set/modules.txt").read_text().splitlines())

def fresh(*args):
    """A first build of the same sources, with a cache of its own: what it says, and its set."""
    where = work / "fresh"
    shutil.rmtree(where / "proj")
    shutil.copytree(proj, where / "proj", ignore=shutil.ignore_patterns(".lake"))
    for entry in (where / "home/.cache/leap").iterdir():
        if entry.name != "toolchains": shutil.rmtree(entry) if entry.is_dir() else entry.unlink()
    code, out = run(where, *(args or ("build",)))
    return code, out, in_set(where) if code == 0 else None

rows, _ = build()
assert "artifact" in rows["Proj"] and "Proj" in in_set(work / "waits"), rows["Proj"]

write("M5", source["M5"] + "theorem M5.new : 1 = 1 := rfl\n")
rows, out = build()
assert rows["Proj"].get("waiting") and "artifact" not in rows["Proj"], (rows["Proj"], out)
assert "Proj" not in in_set(work / "waits") and "Built Proj" in out, out
rows, out = build()
assert rows["Proj"].get("waiting") and all(row.get("cached") for row in rows.values()) and "up to date" in out, (rows, out)
print("after an edit the root waits, and a build with nothing changed has nothing to do")

def edit(m, name): write(m, source[m] + f"theorem {m}.{name} : 1 = 1 := rfl\n")

(proj / "Use.lean").write_text("import Proj\ntheorem use : 1 = 1 := M5.new\n#print axioms use\n")
def whole_again():
    rows, out = build()
    code, _, whole = fresh()
    assert code == 0 and "waiting" not in rows["Proj"] and in_set(work / "waits") == whole, (rows["Proj"], out)
code, out = run(work / "waits", "lean", "Use.lean")
assert code == 0 and "does not depend on any axioms" in out, out
whole_again()

# What takes the workspace's build as it is: `lake env lean`, and the export, which prints nothing else.
edit("M5", "more")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
code, out = run(work / "waits", "env", "lean", "Use.lean", options=())
assert code == 0 and "does not depend on any axioms" in out, out
edit("M5", "again")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
done = subprocess.run(["leap", "export", "Proj"], executable=leap, cwd=proj, capture_output=True, text=True, env={**os.environ, "HOME": str(work / "waits/home")}, timeout=300)
assert done.returncode == 0 and all(line.startswith("{") for line in done.stdout.splitlines()) and '"again"' in done.stdout, (done.stdout[:2000], done.stderr)
whole_again()

# An executable whose root waits, with nothing else to do.
edit("M5", "app")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
code, out = run(work / "waits", "build", "app")
assert code == 0 and "Proj" in in_set(work / "waits"), out
app = subprocess.run([proj / ".lake/build/bin/app"], cwd=proj, capture_output=True, text=True, env={**os.environ, "HOME": str(work / "waits/home")}, timeout=300)
assert app.returncode == 0 and app.stdout == "ran\n", app
print("what first needs the root has it committed, as a first build makes it")

# A module that turns into a root of imports alone: nothing keeps what it was, nor a module over it.
code, out = run(work / "waits", "build", "Above")
assert code == 0 and "Above" in in_set(work / "waits"), out
(proj / "Other.lean").write_text("import Proj.M1\n")
edit("M7", "other")
rows, _ = build()
assert rows["Other"].get("waiting") and not {"Other", "Above"} & in_set(work / "waits").keys(), (rows["Other"], in_set(work / "waits"))
code, out = run(work / "waits", "build", "Above")
assert code == 1 and "other" in out, out
print("an earlier artifact of a root that waits is in no set")

# A linter that looks for a file at the end of the root, silently: the next build asks it again.
plain = source["M11"]
write("M11", """import Lean
open Lean Elab Command
initialize addLinter { run := fun stx => do
  if stx.isOfKind ``Parser.Command.eoi && (← getMainModule) == `Proj then
    if ← System.FilePath.pathExists "warn" then logWarning "the file is there" }
""")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
(proj / "warn").write_text("")
rows, out = build()
assert "the file is there" in out, out
code, out = run(work / "waits", "build", "--wfail")
assert code == 1 and "the file is there" in out, out
(proj / "warn").unlink()
# With the edit undone, only the root is left to build: it is not left waiting.
write("M11", plain)
rows, _ = build()
assert "artifact" in rows["Proj"], rows["Proj"]
print("what a linter reads at the end of the root is read again")

# The root changes while the build runs, before it is elaborated: into other imports, whose build is not the first's, and
# into more than imports, which the kernel gets in this build.
root = (proj / "Proj.lean").read_text()
kept = source["M9"]
def rewrites(name, text): return kept + f"theorem M9.{name} : 1 = 1 := rfl\n#eval IO.FS.writeFile \"Proj.lean\" {json.dumps(text)}\n"
write("M9", rewrites("imports", root + "-- Changed.\n"))
rows, _ = build()
assert rows["Proj"].get("waiting") and (proj / "Proj.lean").read_text() != root, rows["Proj"]
(proj / "Proj.lean").write_text(root)
rows, _ = build()
assert "artifact" in rows["Proj"] and not rows["Proj"].get("cached"), rows["Proj"]
write("M9", rewrites("declares", root + "theorem more : 1 = 1 := rfl\n"))
rows, out = build()
assert "artifact" in rows["Proj"] and "Proj" in in_set(work / "waits") and out.count("does more than import") == 1, (rows["Proj"], out)
(proj / "Proj.lean").write_text(root)
write("M9", kept)
edit("M5", "back")
rows, out = build()
assert "artifact" in rows["Proj"] and "does more than import" not in out, (rows["Proj"], out)
edit("M5", "last")
rows, _ = build()
assert rows["Proj"].get("waiting"), rows["Proj"]
print("a root that changes during the build is built as it was read")

# Two axioms of one name and another type: only the kernel's view of all imports has both.
write("M7", source["M7"] + "axiom clash : Nat\n")
write("M8", source["M8"] + "axiom clash : Bool\n")
rows, out = build(1)
code, first, _ = fresh()
said = lambda out: [line for line in out.splitlines() if "clash" in line]
assert code == 1 and said(out) and said(out) == said(first) and rows["Proj"]["status"] == "failed", (out, first)
print("imports that clash fail the build itself, with a first build's error")

# A theorem twice whose statement has another name of both: each means its own module's.
for m in ("M7", "M8"): write(m, "theorem p : True := True.intro\ntheorem q : p = p := rfl\n")
code, out = run(work / "waits", "build")
first, said_first, _ = fresh()
assert code == first and "waiting" not in (proj / ".lake/leap/build/status.jsonl").read_text(), (out, said_first)
print("a repeated name that only looks the same is left to the kernel")
print("leap-build waiting-root: pass")
PY
