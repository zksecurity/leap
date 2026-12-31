#!/usr/bin/env bash
# `leap env lean --run` over modules that are built and that the workspace's set has lost, as a module below them has another build: the script
# runs over the very builds that they were, where the cache has them over the present ones, and elaborates none of them. Else it is refused with
# an error that says so and names `leap build`. `leap export` of the modules that the script imports does the same, and its output stays the same.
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
python3 -B - "$leap" "$work" "$here/root/lean-toolchain" "$ELAN_HOME/toolchains/$LEAN_ELAN/bin/lake" <<'PY'
import json, os, subprocess, sys
from pathlib import Path

leap, work, toolchain, lake = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]).read_text(), sys.argv[4]
(work / "leap").symlink_to(leap)
bad = []

def project(name, system):
    """A library in three files, each over the one before, with the module system or without, and a script over the last."""
    at = work / name; (at / "Top").mkdir(parents=True)
    pre, public = ("module\n", "public ") if system else ("", "")
    (at / "lean-toolchain").write_text(toolchain)
    (at / "lakefile.toml").write_text('name = "top"\ndefaultTargets = ["Top"]\n[[lean_lib]]\nname = "Top"\n')
    (at / "Top/Low.lean").write_text(f"{pre}{public}theorem low (n : Nat) : 0 + n = n := by simp\n{public}def one : Nat := 1\n")
    (at / "Top/Mid.lean").write_text(f"{pre}{public}import Top.Low\n{public}theorem mid (n : Nat) : 0 + n = n := low n\n{public}def two : Nat := one + 1\n")
    (at / "Top.lean").write_text(f"{pre}{public}import Top.Mid\n{public}def three : Nat := two + 1\n")
    (at / "S.lean").write_text('import Top\ndef main (args : List String) : IO Unit := IO.println s!"ran {three} {args}"\n')
    return at

def run(at, *args):
    r = subprocess.run([work / "leap", *args], cwd=at, capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr

exports = {}
def expect(what, at, code=0, out="ran 3 [a]\n", parts=()):
    got = run(at, "env", "lean", "--run", "S.lean", "a")
    if got[0] != code or (out is not None and got[1:] != (out, "")) or not all(p in got[1] + got[2] for p in parts): bad.append(f"{what}: {got}")
    imports, name = [l.split()[1] for l in (at / "S.lean").read_text().splitlines() if l.startswith("import ")], NAMES.get(at.name, "three")
    got = run(at, "export", *imports, "--", name)
    if got[0] != code or not all(p in got[2] for p in parts): bad.append(f"{what}, export: {(got[0], got[1][:300], got[2])}")
    elif code == 0 and (got[2] or f'"{name}"' not in got[1] or got[1] != exports.setdefault(at.name, got[1])): bad.append(f"{what}, export: {(got[1][:300], got[2])}")

def build(at, *targets):
    code, out, err = run(at, "build", *targets)
    assert code == 0, (at.name, targets, out + err)

def edit(file, text): file.write_text(file.read_text() + text)

NAMES = {"waits": "m0", "one": "says", "two": "says"}
REPLACED = "leap's build of {} is over a build that leap has replaced since"
def refused(what, at, module): expect(what, at, 1, None, [REPLACED.format(module), "`leap build`"])

for system in (False, True):
    kind = "with modules" if system else "without modules"
    public = "public " if system else ""
    at = project("m" if system else "f", system); low, mid = at / "Top/Low.lean", at / "Top/Mid.lean"
    # What an import does when it is elaborated is not done again for a script.
    if not system: mid.write_text("import Lean\n" + mid.read_text() + 'run_cmd IO.FS.withFile "journal" .append (·.putStrLn "again")\n')
    journal = lambda: (at / "journal").read_text() if not system else ""
    build(at); expect(f"{kind}, as built", at)
    # Another build below them, by which they could be others: the builds over it are not there.
    first = low.read_text(); edit(low, f"{public}theorem more : 1 = 1 := rfl\n"); build(at, "Top.Low"); before = journal()
    refused(f"{kind}, the lowest alone is built again", at, "Top.Mid")
    if journal() != before: bad.append(f"{kind}: the script elaborated an import")
    # The one that they were built over: they are what they were.
    second = low.read_text(); low.write_text(first); build(at, "Top.Low"); expect(f"{kind}, the lowest as it was", at)
    low.write_text(second); build(at); expect(f"{kind}, all is built again", at)
    if system:
        # What an importer doesn't see.
        for n in range(2): edit(low, f"\n\ntheorem hidden{n} : 2 = 2 := rfl\n"); build(at, *(("Top.Low",) if n else ())); expect(f"{kind}, after an edit that importers don't see ({n})", at)
        expect(f"{kind}, once more", at)
        build(at); expect(f"{kind}, after another build", at)
        old = mid.read_text(); edit(mid, "public theorem changed : 1 = 1 := rfl\n"); expect(f"{kind}, a changed import that the set has", at)
        edit(low, "\ntheorem hidden2 : 2 = 2 := rfl\n"); build(at, "Top.Low"); refused(f"{kind}, a changed import that it has lost", at, "Top.Mid")
        mid.write_text(old); expect(f"{kind}, the import as it was", at)
        # A module whose name needs quotes, and one with quotes that it doesn't need.
        (at / "Top/x-y.lean").write_text("module\npublic import Top.Low\npublic def quoted : Nat := one\n"); build(at, "+Top.«x-y»"); was = run(at, "export", "Top.«x-y»", "--", "quoted")
        edit(low, "\n\ntheorem hiddenToo : 2 = 2 := rfl\n"); build(at, "Top.Low")
        for module in ("Top.«x-y»", "«Top».«x-y»"):
            got = run(at, "export", module, "--", "quoted")
            if got != was or was[0] != 0: bad.append(f"{kind}, the export of {module}: {(got[0], got[1][:300], got[2])}, was {(was[0], was[1][:300], was[2])}")
    # One that was never built is Lean's error.
    (at / "T.lean").write_text("import Top.New\ndef main : IO Unit := pure ()\n"); (at / "Top/New.lean").write_text("module\n" if system else "")
    code, out, err = run(at, "env", "lean", "--run", "T.lean")
    if code != 1 or "Top/New.olean" not in out + err: bad.append(f"{kind}, an import that was never built: {code} {out + err}")
    code, out, err = run(at, "export", "Top", "Top.New")
    if code != 1 or out or "unknown module 'Top.New'" not in err: bad.append(f"{kind}, the export of a module that was never built: {code} {out[:300]} {err}")

# The build itself elaborates no module that it may only take from the cache, though this one lacks it: a command in it would write a file.
at = project("guard", False); edit(at / "Top/Mid.lean", 'run_cmd IO.FS.writeFile "written" ""\n'); (at / "Top/Mid.lean").write_text("import Lean\n" + (at / "Top/Mid.lean").read_text())
build(at); (at / "written").unlink(); names = work / "names"
none = work / "none/.cache/leap/toolchains"; none.mkdir(parents=True); base = next((Path(os.environ["HOME"]) / ".cache/leap/toolchains").iterdir()); (none / base.name).symlink_to(base.resolve())
for only, status, wrote in ([f"Other.M{n}" for n in range(9000)] + ["Top.Mid"], "failed", False), ([], "built", True):
    names.write_text("".join(f"{m}\n" for m in only)); out = work / f"out-{status}"
    subprocess.run([leap, "build", "--plan", at / ".lake/leap/plan.json", base.resolve(), out], cwd=at, capture_output=True, env={**os.environ, "HOME": str(work / "none"), "LEAP_TOOLCHAIN": str(base.resolve()), "LEAP_ONLY_CACHED": str(names)})
    rows = {r["module"]: r for r in map(json.loads, (out / "status.jsonl").read_text().splitlines())}
    if (rows["Top.Mid"]["status"], rows["Top.Mid"].get("stage"), (at / "written").exists()) != (status, "only-cached" if only else None, wrote): bad.append(f"a build with {len(only)} modules only from the cache: {rows['Top.Mid']}, written: {(at / 'written').exists()}")

# Lake's older build of an import has other imports than leap's, which counts: one of them is gone by now.
at = project("stock", True); top = (at / "Top.lean").read_text()
(at / "Top/Old.lean").write_text("module\npublic def old : Nat := 5\n"); (at / "Top.lean").write_text("module\npublic import Top.Old\npublic def three : Nat := old\n")
subprocess.run([lake, "build"], cwd=at, check=True, stdout=subprocess.DEVNULL, env={**os.environ, "LAKE_NO_CACHE": "1"})
(at / "Top.lean").write_text(top); build(at); expect("over Lake's older build", at)
edit(at / "Top/Low.lean", "theorem hidden : 2 = 2 := rfl\n"); build(at, "Top.Low"); expect("an import below Lake's older build", at)
(at / "Top/Old.lean").unlink(); (at / ".lake/build/lib/lean/Top/Old.olean").unlink(); expect("an import of Lake's older build is gone", at)

# A root that waited for the kernel has no artifact.
at = work / "waits"; (at / "Lib").mkdir(parents=True); (at / "lean-toolchain").write_text(toolchain)
(at / "lakefile.toml").write_text('name = "waits"\ndefaultTargets = ["Lib", "Root"]\n[[lean_lib]]\nname = "Lib"\n[[lean_lib]]\nname = "Root"\n')
for n in range(6): (at / f"Lib/M{n}.lean").write_text(f"def m{n} : Nat := {n}\n")
(at / "Lib.lean").write_text("".join(f"import Lib.M{n}\n" for n in range(6))); (at / "Root.lean").write_text("import Lib.M0\n")
(at / "S.lean").write_text('import Root\ndef main (args : List String) : IO Unit := IO.println s!"ran {m0 + 3} {args}"\n'); build(at); expect("a root", at)
edit(at / "Lib/M0.lean", "theorem one : 1 = 1 := rfl\n"); build(at)
assert any('"waiting":true' in l for l in (at / ".lake/leap/build/status.jsonl").read_text().splitlines()), "no root waits"
expect("a root that waits", at)
edit(at / "Lib/M0.lean", "theorem two : 2 = 2 := rfl\n"); build(at, "Lib.M0"); refused("a root that waited", at, "Root")
build(at); expect("the root is built again", at)
# A dependency's build is no other one either: another checkout has built what its source is now, over the present build of its import.
dep = work / "dep"; (dep / "Dep").mkdir(parents=True); (dep / "lean-toolchain").write_text(toolchain)
(dep / "lakefile.toml").write_text('name = "dep"\n[[lean_lib]]\nname = "Dep"\n')
word = lambda n: (dep / "Dep/Word.lean").write_text(f'notation "word" => ({n} : Nat)\n')
word(1); (dep / "Dep/Says.lean").write_text("import Dep.Word\ndef says : Nat := word\n")
def user(name):
    at = work / name; at.mkdir(); (at / "lean-toolchain").write_text(toolchain)
    (at / "lakefile.toml").write_text(f'name = "{name}"\n[[require]]\nname = "dep"\npath = "../dep"\n[[lean_lib]]\nname = "Loc"\n')
    (at / "S.lean").write_text('import Dep.Says\ndef main (args : List String) : IO Unit := IO.println s!"ran {says + 2} {args}"\n'); return at
one, two = user("one"), user("two"); build(one, "@dep/+Dep.Says"); expect("over a dependency", one)
word(2); build(two, "@dep/+Dep.Says"); expect("over a dependency, in another checkout", two, out="ran 4 [a]\n")
build(one, "@dep/+Dep.Word"); refused("a dependency that another checkout has built again", one, "Dep.Says")
word(1); build(one, "@dep/+Dep.Word"); expect("the dependency's import as it was", one)
# With a build of Lake's beside it, which has to be taken in, the build's own process looks the dependency's module up again.
(one / "Loc.lean").write_text(f"-- {work}\ndef loc : Nat := 2\n"); subprocess.run([lake, "build", "Loc"], cwd=one, check=True, stdout=subprocess.DEVNULL, env={**os.environ, "LAKE_NO_CACHE": "1"})
word(2); build(one, "@dep/+Dep.Word"); word(1); build(one, "@dep/+Dep.Word")
(one / "S.lean").write_text('import Dep.Says\nimport Loc\ndef main (args : List String) : IO Unit := IO.println s!"ran {says + loc} {args}"\n'); expect("a dependency beside a build of Lake's", one)
if bad: sys.exit("lost builds:\n" + "\n".join(bad))
PY
