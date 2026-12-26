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
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\n')
(proj / "Proj.lean").write_text("-- Only imports.\n" + "".join(f"import Proj.{m}\n" for m in modules))
source = {m: f"theorem {m}.t : {i} + 0 = {i} := rfl\n" for i, m in enumerate(modules)}
# The same lemma twice, as generated ones are: either stands for the other.
for m in ("M3", "M4"): source[m] += "theorem same (n : Nat) : n + 0 = n := rfl\n"
def write(m, text): source[m] = text; (proj / f"Proj/{m}.lean").write_text(text)
for m in modules: write(m, source[m])

def run(where, *args):
    done = subprocess.run(["leap", *args, "--no-cache", "--offline", "-j", "2"], executable=leap, cwd=where / "proj", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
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

(proj / "Use.lean").write_text("import Proj\ntheorem use : 1 = 1 := M5.new\n#print axioms use\n")
code, out = run(work / "waits", "lean", "Use.lean")
assert code == 0 and "does not depend on any axioms" in out, out
rows, out = build()
code, _, whole = fresh()
assert "waiting" not in rows["Proj"] and in_set(work / "waits") == whole, (rows["Proj"], out)
print("what first needs the root has it committed, as a first build makes it")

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
