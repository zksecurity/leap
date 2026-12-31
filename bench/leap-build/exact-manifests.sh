#!/usr/bin/env bash
# Exact builds (`LEAP_EXACT_SET=1`, as the editor's dependency builds) after edits that rebuild one module and leave its
# importers to the cache. Where no import's kernel section changed, each importer gets a present manifest without a check
# by the kernel, and its artifact keeps every section it had. It is the artifact a check writes (the same edit from the
# same state, with the import's earlier artifact taken from the cache, which makes the build check again). Where a section
# did change, the kernel checks the importers again. Every artifact is then the one that a build from nothing makes. The
# build after either finds every module as it is.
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
export HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")" "$work/proj/Proj"
ln -s "$scratch/deps/leap/$name" "$base"
cp "$here/root/lean-toolchain" "$work/proj/lean-toolchain"
python3 -B - "$leap" "$work" <<'PY'
import json, os, re, shutil, subprocess, sys
from pathlib import Path

leap, work = sys.argv[1], Path(sys.argv[2])
proj, cache = work / "proj", work / "home/.cache/leap"
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\nglobs = ["Proj.+"]\n')

def base(doc="The number.", comment="-- one line\n", proof="Nat.add_zero n", body="10"):
    return f"""module

{comment}
/-- {doc} -/
public def number : Nat := {body}
@[expose] public def exposed : Nat := 42
def helper (n : Nat) : Nat := n + 1
public partial def search (n : Nat) : Nat := if n % 7 = 0 then n else search (n + 1)
public theorem step (n : Nat) : n + 0 = n := {proof}
"""

# A chain and a diamond of importers, with unexposed and partial definitions exported as axioms below and among them.
(proj / "Proj/Base.lean").write_text(base())
(proj / "Proj/Left.lean").write_text("module\npublic import Proj.Base\n/-- Left. -/\npublic def left : Nat := number + 1\npublic theorem left_step (n : Nat) : n + 0 = n := step n\n")
(proj / "Proj/Right.lean").write_text("module\npublic import Proj.Base\n@[expose] public def right : Nat := exposed\npublic theorem right_eq : right = 42 := rfl\n")
(proj / "Proj/Join.lean").write_text("module\npublic import Proj.Left\npublic import Proj.Right\npublic theorem join (n : Nat) : n + 0 = n := left_step n\n")
(proj / "Proj/Top.lean").write_text("module\npublic import Proj.Join\ninductive Tree where | leaf | node (l r : Tree)\npublic theorem top : right = 42 := right_eq\n")
(proj / "Proj/Loop.lean").write_text("module\npublic import Proj.Base\npublic partial def twice (n : Nat) : Nat := if n = 0 then search 1 else twice (n / 2)\n")
# Unsafe definitions, two mutual ones and one alone, among safe ones and theorems about them, and an importer whose proofs name
# what follows them.
(proj / "Proj/Unsafe.lean").write_text("""module
public import Proj.Base
@[expose] public def before (n : Nat) : Nat := n + exposed
mutual
public unsafe def ping (n : Nat) : Nat := if n = 0 then before 0 else pong (n - 1)
public unsafe def pong (n : Nat) : Nat := if n = 0 then before 1 else ping (n - 1)
end
public unsafe def alone (n : Nat) : Nat := if n = 0 then ping 0 else alone (n - 1)
@[implemented_by ping] public opaque pinged (n : Nat) : Nat
public inductive Kind where | one | two (k : Kind)
public theorem after : before 1 = 43 := rfl
""")
(proj / "Proj/Above.lean").write_text("module\npublic import Proj.Unsafe\npublic theorem above (h : Kind.two .one = .two .one) : before 1 = 43 := (fun _ => after) h\n")
# Unsafe definitions a program puts in one declaration though none names another, which their bodies don't tell.
(proj / "Proj/Block.lean").write_text("""module
public import Proj.Base
public meta import Lean.Elab.Command
open Lean Elab Command
run_cmd liftCoreM do
  let all := [`blockOne, `blockTwo, `blockThree]
  addDecl <| .mutualDefnDecl <| all.map fun name =>
    { name, levelParams := [], type := mkConst ``Nat, value := mkConst ``exposed, hints := .opaque, safety := .unsafe, all }
public theorem after_block : 1 + 1 = 2 := rfl
""")
(proj / "Proj/Uses.lean").write_text("module\npublic import Proj.Loop\npublic def uses : Nat := twice 3 + search 2\npublic theorem uses_eq : uses = twice 3 + search 2 := by unfold uses; rfl\n")
# A module that realizes a theorem an import has where the module doesn't see it, and so takes that import's.
def hidden(proof):
    (proj / "Proj/Hidden.lean").write_text(f"module\npublic theorem hiddenTrue : True := {proof}\n")
hidden("True.intro")
(proj / "Proj/Bridge.lean").write_text("module\nimport Proj.Hidden\npublic theorem bridge : True := True.intro\n")
(proj / "Proj/Takes.lean").write_text("module\nimport Proj.Bridge\nimport Lean\nopen Lean\nrun_meta do\n  if (← getEnv).containsOnBranch `hiddenTrue then throwError \"a visible import\"\n  Meta.realizeConst ``True `hiddenTrue do\n    addDecl <| .thmDecl { name := `hiddenTrue, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }\n")
KERNEL = 5
importers = ["Proj.Left", "Proj.Right", "Proj.Join", "Proj.Top", "Proj.Loop", "Proj.Uses", "Proj.Unsafe", "Proj.Above", "Proj.Block"]

def build(label):
    env = dict(os.environ, LEAP_EXACT_SET="1")
    p = subprocess.run(["leap", "build", "--no-cache", "--offline"], executable=leap, cwd=proj, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = (proj / ".lake/leap/build.log").read_text() if (proj / ".lake/leap/build.log").exists() else ""
    assert p.returncode == 0, f"{label}: {p.stdout}\n{log}"
    rows = {r["module"]: r for r in map(json.loads, (proj / ".lake/leap/build/status.jsonl").open())}
    assert all(r["status"] == "built" for r in rows.values()), f"{label}: {rows}"
    renewed = re.search(r"^renewed (\d+) manifests; checked again: (.*)$", log, re.M)
    repacked = re.search(r"^repacked (\d+) modules", log, re.M)
    return rows, (int(renewed[1]), renewed[2]) if renewed else None, int(repacked[1]) if repacked else 0

def sections(artifact):
    """An artifact's header with its manifest, and its sections by number (`directory_refs_prehashed`, leap/src/artifact.rs)."""
    b = (cache / f"artifacts/{artifact}.oleap").read_bytes()
    end = int.from_bytes(b[12:16], "little")
    count = next(c for c in range(1, 10) if int.from_bytes(b[end - c * 56 - 8:end - c * 56 - 4], "little") == c)
    found = {}
    for at in range(end - count * 56, end, 56):
        offset, length = int.from_bytes(b[at + 8:at + 16], "little"), int.from_bytes(b[at + 16:at + 24], "little")
        found[int.from_bytes(b[at:at + 4], "little")] = b[offset:offset + length]
    assert KERNEL in found, found.keys()
    return b[:end - count * 56], found

def exact(rows):
    """Every manifest names the present artifacts: another build takes each module as it is."""
    again, renewed, repacked = build("the build after")
    assert renewed is None and repacked == 0, (renewed, repacked)
    assert {m: r["artifact"] for m, r in again.items()} == {m: r["artifact"] for m, r in rows.items()}
    assert not any(r.get("ifaceHit") for r in again.values()), again

def state(source, target):
    for part in ("home/.cache/leap", "proj"):
        if (target / part).exists(): shutil.rmtree(target / part)
        shutil.copytree(source / part, target / part, symlinks=True)

first, _, _ = build("from nothing")
exact(first)
state(work, work / "saved")

for label, change in (("a doc string", dict(doc="Another number.")), ("a comment a line longer", dict(comment="-- one line\n-- another\n"))):
    state(work / "saved", work)
    (proj / "Proj/Base.lean").write_text(base(**change))
    rows, renewed, repacked = build(label)
    assert rows["Proj.Base"].get("cached") is None and all(rows[m].get("cached") for m in importers), f"{label}: {rows}"
    assert rows["Proj.Base"]["artifact"] != first["Proj.Base"]["artifact"], label
    assert renewed == (len(importers), "none") and repacked == 0, f"{label}: {renewed}, {repacked} repacked"
    exact(rows)
    made = {m: sections(rows[m]["artifact"]) for m in importers}
    for m in importers:
        assert made[m][1] == sections(first[m]["artifact"])[1], f"{label}: {m} did not keep its sections"
    # The same edit, checked again by the kernel.
    state(work / "saved", work)
    gone = list((cache / "artifacts").glob(f"{first['Proj.Base']['artifact']}*"))
    assert len(gone) == 1, gone
    gone[0].unlink()
    (proj / "Proj/Base.lean").write_text(base(**change))
    checked, renewed, repacked = build(f"{label}, checked again")
    assert renewed is not None and renewed[0] == 0 and repacked == len(importers), f"{label}: {renewed}, {repacked} repacked"
    assert checked["Proj.Base"]["artifact"] == rows["Proj.Base"]["artifact"], label
    for m in importers:
        assert checked[m]["artifact"] == rows[m]["artifact"], f"{label}: {m} differs from what a check writes"
    print(f"{label}: {len(importers)} manifests renewed, the artifacts a check writes")

for label, change in (("another proof term", dict(proof="(fun h => h) (Nat.add_zero n)")), ("an unexposed body", dict(body="11"))):
    state(work / "saved", work)
    (proj / "Proj/Base.lean").write_text(base(**change))
    rows, renewed, repacked = build(label)
    assert all(rows[m].get("cached") for m in importers), f"{label}: {rows}"
    assert renewed == (0, f"{len(importers)} an import's kernel section changed") and repacked == len(importers), f"{label}: {renewed}, {repacked} repacked"
    exact(rows)
    for entry in cache.iterdir():
        if entry.name != "toolchains": shutil.rmtree(entry) if entry.is_dir() else entry.unlink()
    shutil.rmtree(proj / ".lake")
    fresh, _, _ = build(f"{label}, from nothing")
    assert {m: r["artifact"] for m, r in fresh.items()} == {m: r["artifact"] for m, r in rows.items()}, label
    print(f"{label}: {repacked} checked again, the artifacts of a build from nothing")

# A module whose listing differs from what the kernel recorded, found when its artifact is to be stored
# (`LEAP_TEST_RECORDED_FAULT`), on each route there. A module converted from stock's `.olean` has its case in
# `bench/gate/stock-olean.sh`.
def references():
    """Where the cache's index, whose entries name no module, and the project name an artifact: pairs of the file and the hash."""
    return {(str(f), artifact.decode()) for d in (cache / "index", proj / ".lake/leap") for f in (d.rglob("*") if d.exists() else ())
            if f.is_file() and f.suffix != ".oleap" for artifact in re.findall(rb'"artifact": ?"([0-9a-f]{64})"', f.read_bytes())}

def module_of(artifact):
    """The module in the header of an artifact, which must be there (`directory_refs_prehashed`, leap/src/artifact.rs)."""
    file = next((f for f in (cache / f"artifacts/{artifact}.oleap", proj / f".lake/leap/build/artifacts/{artifact}.oleap") if f.exists()), None)
    assert file, f"a reference to an artifact that is not there: {artifact}"
    head = file.read_bytes()[:4096]
    return head[92:92 + int.from_bytes(head[88:92], "little")].decode()

def new_references(before, module):
    return {(f, a) for f, a in references() - before if module_of(a) == module}

def faulty(module, change):
    """The saved state with the edit `change`, built with a difference in `module`: the exit code, the output and the log, this
    build's own rows, and what names an artifact of that module that didn't before."""
    state(work / "saved", work)
    (proj / "Proj/Base.lean").write_text(base(**change))
    name = module.split(":")[0]
    status = proj / ".lake/leap/build/status.jsonl"
    before = references()
    assert any(f.startswith(str(cache / "index")) and a == first[name]["artifact"] for f, a in before), f"no entry of {name} in the cache's index"
    env = dict(os.environ, LEAP_EXACT_SET="1", LEAP_TEST_RECORDED_FAULT=module)
    p = subprocess.run(["leap", "build", "--no-cache", "--offline"], executable=leap, cwd=proj, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = proj / ".lake/leap/build.log"
    return p.returncode, p.stdout + (log.read_text() if log.exists() else ""), {r["module"]: r for r in map(json.loads, status.open())}, new_references(before, name)

# What the cases below rely on: an entry only in the cache's index is seen, by the module of the artifact it names, and one
# that names no artifact is an error.
state(work / "saved", work)
before, planted = references(), "ab" * 32
shutil.copy(cache / f"artifacts/{first['Proj.Left']['artifact']}.oleap", cache / f"artifacts/{planted}.oleap")
entry = next(Path(f) for f, a in sorted(before) if f.startswith(str(cache / "index")) and a == first["Proj.Left"]["artifact"])
entry.write_text(entry.read_text().replace(first["Proj.Left"]["artifact"], planted))
assert new_references(before, "Proj.Left") == {(str(entry), planted)} and not new_references(before, "Proj.Base")
(cache / f"artifacts/{planted}.oleap").unlink()
try: new_references(before, "Proj.Left")
except AssertionError as e: assert planted in str(e)
else: raise AssertionError("a reference to no artifact was not seen")

DIFFERS = r"the module lists \S+ as .*the kernel has it as"
proof = dict(proof="(fun h => h) (Nat.add_zero n)")
# The build stops, and has nothing of the module for the next build. One that a session refuses, a lane then finds in the
# cache and checks again itself: with a difference there too, the build ends in that lane.
for label, module, change, at in (("a module built", "Proj.Base", dict(body="12"), r"Proj\.Base"),
                                  ("a module checked again", "Proj.Left", proof, r"panicked at src/build/checkpoint\.rs\S*\nProj\.Left"),
                                  ("a manifest renewed", "Proj.Left", dict(doc="Another number."), r"panicked at src/build/checkpoint\.rs\S*\nProj\.Left")):
    code, out, _, new = faulty(module, change)
    assert code != 0 and re.search(at + r"[^\n]*(\n[^\n]*)?" + DIFFERS, out), f"{label}: {code}: {out}"
    assert not new, f"{label}: {new}"
    rows, _, _ = build(f"{label}, without the difference")
    exact(rows)
    print(f"{label}: a listing that differs ends the build, with nothing stored for the next one")
# With a difference on one route only, the module goes on to the next, and the build writes what it writes without one.
for label, module, change, said in (("a session", "Proj.Left:Session", proof, "Proj.Left: kernel repack failed, rebuilding from source: "),
                                    ("a renewal", "Proj.Left:Renewed", dict(doc="Another number."), "Proj.Left: checking it again: ")):
    code, out, rows, _ = faulty(module, change)
    assert code == 0 and re.search(re.escape(said) + DIFFERS, out), f"{label}: {code}: {out}"
    assert all(r["status"] == "built" for r in rows.values()), f"{label}: {rows}"
    exact(rows)
    state(work / "saved", work)
    (proj / "Proj/Base.lean").write_text(base(**change))
    plain, _, _ = build(f"{label}, without a difference")
    assert {m: r["artifact"] for m, r in rows.items()} == {m: r["artifact"] for m, r in plain.items()}, label
    print(f"{label}: a listing that differs has the module checked again")
# A cached module that has an import's theorem with a proof the import no longer has is built from source, on both routes: the
# session's first, and then the lane's, which finds it in the cache.
code, out, rows, _ = faulty("Proj.Left:Taken", proof)
assert code == 0 and out.count("Proj.Left: building it from source: an import has another proof") >= 2, f"another proof of an import's: {code}: {out}"
assert not rows["Proj.Left"].get("cached") and all(r["status"] == "built" for r in rows.values()), rows
exact(rows)
print("another proof of an import's: the module is built from source")
# The same after an edit of that proof alone, which leaves the module's key as it was.
state(work / "saved", work)
assert first["Proj.Takes"]["compared"]["imported"] == 1, first["Proj.Takes"]
hidden("id True.intro")
rows, _, _ = build("an import's proof edited")
said = (proj / ".lake/leap/build.log").read_text()
assert "Proj.Takes: building it from source: an import has another proof" in said and not rows["Proj.Takes"].get("cached"), (rows["Proj.Takes"], said)
assert rows["Proj.Bridge"].get("cached") and rows["Proj.Takes"]["compared"]["proofs"] == 1, rows
exact(rows)
print("an import's proof edited: the module that took the theorem is built from source")
print("leap-build exact-manifests: pass")
PY
