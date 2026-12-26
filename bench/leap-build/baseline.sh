#!/usr/bin/env bash
# Library builds (`leap build`) after an edit whose importers need not see it, here another proof term: the importers stay
# cached, and the next edit above them finds the kernel's baseline (`resolve_kernel_baseline`), so that the kernel checks
# only the modules built from source, also with `import all` edges between cached importers and with an importer that an
# exact build brought up to date in between. A module that sees the edited one privately is built again with it, and is
# not built from source once more by the next edit above.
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
proj = work / "proj"
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\nglobs = ["Proj.+"]\n')
STEPS = iter(range(1, 1000))

def edited(name, text):
    (proj / f"Proj/{name}.lean").write_text(text)

def base(k):
    return "module\npublic theorem step (n : Nat) : n + 0 = n := " + "(fun h => h) (" * k + "Nat.add_zero n" + ")" * k + "\npublic def shown : Nat := 1\n"

def top(k):
    return f"module\npublic import Proj.Hub\npublic theorem top{k} (n : Nat) : n + 0 = n := hub n\n"

# Hub imports all of Side, which lies above the edited Base: Side and Hub are cached, and neither they nor Top see Base's
# private part.
edited("Base", base(0))
edited("Side", "module\npublic import Proj.Base\ntheorem side_private (n : Nat) : n + 0 = n := step n\npublic theorem side (n : Nat) : n + 0 = n := side_private n\n")
edited("Other", "module\npublic import Proj.Base\npublic theorem other (n : Nat) : n + 0 = n := step n\n")
edited("Hub", "module\nimport all Proj.Side\npublic import Proj.Side\npublic import Proj.Other\npublic theorem hub (n : Nat) : n + 0 = n := side_private n\n")
edited("Top", top(0))

def build(label, *targets, exact=False):
    env = dict(os.environ, **({"LEAP_EXACT_SET": "1"} if exact else {}))
    p = subprocess.run(["leap", "build", "--no-cache", "--offline", *targets], executable=leap, cwd=proj, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = proj / ".lake/leap/build.log"
    log = log.read_text() if log.exists() else ""
    assert p.returncode == 0, f"{label}: {p.stdout}\n{log}"
    rows = [json.loads(l) for l in (proj / ".lake/leap/build/status.jsonl").open()]
    assert all(r["status"] == "built" for r in rows), f"{label}: {rows}"
    count = lambda e: int(m[1]) if (m := re.search(e, log, re.M)) else 0
    return sorted(r["module"][5:] for r in rows if not r.get("cached")), count(r"^repacked (\d+) modules"), count(r"^renewed (\d+) manifests")

def expect(label, got, built, checked=0):
    print(f"baseline: {label}: built {' '.join(got[0]) or 'nothing'}, {got[1]} repacked, {got[2]} renewed")
    assert got == (built, checked, 0), f"{label}: expected {built} built and {checked} repacked"

build("from nothing")
edited("Base", base(1))
expect("another proof in Base", build("base"), ["Base"])
edited("Top", top(1))
expect("then an edit above", build("top"), ["Top"])

# Side brought up to date by an exact build, its importer Hub not: both take part in the baseline.
edited("Base", base(2))
expect("a third proof", build("base again"), ["Base"])
build("exact", "Proj.Side", exact=True)
edited("Top", top(2))
expect("after an exact build of Side", build("mixed"), ["Top"])

# Seer sees Base privately and is built again with it. Above it, Top finds Seer over the present Base and Other over the
# earlier one: Other is checked again, and Seer is not built from source a second time.
edited("Seer", "module\nimport all Proj.Base\npublic import Proj.Base\npublic theorem seer (n : Nat) : n + 0 = n := step n\n")
build("seer")
edited("Base", base(3))
expect("a proof that Seer sees", build("base seen"), ["Base", "Seer"])
edited("Top", top(3).replace("public import Proj.Hub", "public import Proj.Hub\npublic import Proj.Seer"))
got = build("above seer")
print(f"baseline: then an edit above Seer: built {' '.join(got[0])}, {got[1]} repacked, {got[2]} renewed")
assert got[0] == ["Top"] and got[1] == 3, got

# Seer sees Below privately, and Ground plainly. It is built with a new private theorem of Below, and Ground gets another
# proof afterwards: Seer names Below's present artifact and Ground's earlier one, Other2 Below's earlier one. The next edit
# above finds Seer cached, and must not check it over an earlier Below, which has no such theorem.
def below(extra):
    return "module\npublic theorem low (n : Nat) : n + 0 = n := Nat.add_zero n\n" + extra
edited("Below", below(""))
edited("Ground", "module\npublic theorem ground (n : Nat) : 0 + n = n := Nat.zero_add n\n")
edited("Other2", "module\npublic import Proj.Below\npublic theorem other2 (n : Nat) : n + 0 = n := low n\n")
edited("Seer2", "module\nimport all Proj.Below\nimport Proj.Ground\npublic theorem seer2 (n : Nat) : n + 0 = n := low n\n")
edited("Above", "module\npublic import Proj.Other2\npublic import Proj.Seer2\npublic theorem above (n : Nat) : n + 0 = n := other2 n\n")
build("the five")
edited("Below", below("theorem helper (n : Nat) : n + 0 = n := Nat.add_zero n\n"))
edited("Seer2", "module\nimport all Proj.Below\nimport Proj.Ground\npublic theorem seer2 (n : Nat) : n + 0 = n := helper n\n")
expect("a private theorem that Seer2 uses", build("helper"), ["Below", "Seer2"])
edited("Ground", "module\npublic theorem ground (n : Nat) : 0 + n = n := (fun h => h) (Nat.zero_add n)\n")
expect("another proof in Ground", build("ground"), ["Ground"])
edited("Above", "module\npublic import Proj.Other2\npublic import Proj.Seer2\npublic theorem above2 (n : Nat) : n + 0 = n := seer2 n\n")
expect("then an edit above", build("above"), ["Above"], checked=1)

# Top sees Base privately: Base's present artifact is the one it is built over.
edited("Top", "module\nimport all Proj.Base\npublic import Proj.Hub\ntheorem priv (n : Nat) : n + shown = n + 1 := rfl\n")
assert build("private")[0] == ["Top"]
edited("Base", base(4))
assert build("a proof below a private import")[0] == ["Base", "Seer", "Top"], "a module that sees the proof was left cached"

# Stamp's statement holds what the environment says as it is built. Watch and Sees import it, Watch with Secret's private
# part, and Hides is over an earlier Secret. The cache's entry of Stamp is made to name its artifact over an earlier
# Under, as no build leaves it: Stamp cannot be restored and is built again, and so are its importers, if it changed.
def artifact(name):
    rows = [json.loads(l) for l in (proj / ".lake/leap/build/status.jsonl").open()]
    return next(r["artifact"] for r in rows if r["module"] == f"Proj.{name}")

def spoil_stamp(present, early, messages=None):
    entries = [p for p in (work / "home/.cache/leap/index").rglob("*") if p.is_file() and present in p.read_text()]
    assert present != early and entries, "no cache entry names Stamp's artifact"
    for p in entries:
        entry = json.loads(p.read_text().replace(present, early))
        if messages: entry["messages"] = messages
        p.write_text(json.dumps(entry))

def run(stamp, *args, cwd=proj, tmp=os.environ.get("TMPDIR", "/tmp")):
    return subprocess.run(["leap", *args], executable=leap, cwd=cwd, env=dict(os.environ, STAMP=stamp, TMPDIR=tmp), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

def secret(n):
    return f"module\nnoncomputable def secret : Nat := {n}\npublic theorem open_ (n : Nat) : n + 0 = n := Nat.add_zero n\n"

def use(k):
    return f"module\nimport all Proj.Hides\npublic import Proj.Stamp\npublic theorem use{k} (n : Nat) : n + 0 = n := hides n\n"

os.environ["STAMP"] = "1"
edited("Secret", secret(0))
edited("Under", "module\npublic def under : Nat := 0\n")
edited("Stamp", """module
public import Proj.Under
public meta import Lean
elab "stamped" : term => return Lean.mkNatLit (← IO.getEnv "STAMP").get!.toNat!
public theorem stamp : stamped > 0 := by decide
""")
edited("Hides", "module\npublic import Proj.Secret\npublic theorem hides (n : Nat) : n + 0 = n := open_ n\n")
build("over the first Secret")
early = artifact("Stamp")
edited("Secret", secret(1))
edited("Watch", "module\nimport all Proj.Secret\npublic import Proj.Stamp\ntheorem watch : secret = 1 := rfl\n")
edited("Sees", "module\npublic import Proj.Stamp\ntheorem sees : 1 > 0 := stamp\n")
expect("a private definition that Watch sees", build("the second Secret"), ["Secret", "Sees", "Watch"])
edited("Under", "module\npublic def under : Nat := 0\npublic def more : Nat := 0\n")
expect("one more definition in Under", build("under"), ["Sees", "Stamp", "Under", "Watch"])

# Also is to be built and needs Stamp. Sees comes from the cache at first, and fails once it is built over the new Stamp:
# so does the build.
spoil_stamp(artifact("Stamp"), early)
edited("Also", "module\npublic import Proj.Stamp\n")
out = run("2", "build", "--no-cache", "--offline", "Proj.Sees", "Proj.Also")
assert out.returncode == 1 and "- Proj.Sees" in out.stdout, f"a module's failure after its restore was not told: {out.stdout}"
print("baseline: a cached module that fails when it is built again: the build failed")
(proj / "Proj/Sees.lean").unlink()

# The entry also has a warning, which Stamp's build does not give: the build has none to tell or to fail on.
spoil_stamp(artifact("Stamp"), early, "1:0: warning: stale\n")
edited("Also", "module\npublic import Proj.Stamp\npublic theorem also : 0 = 0 := rfl\n")
out = run("4", "build", "--no-cache", "--offline", "--wfail", "Proj.Stamp", "Proj.Also")
assert out.returncode == 0 and "stale" not in out.stdout, f"a warning of a module's earlier build was told: {out.stdout}"
print("baseline: a cached module with a warning, built again without one: no warning")
(proj / "Proj/Also.lean").unlink()

# Use finds Hides cached over the earlier Secret, its baseline. No module to build sees Secret privately, until Stamp
# cannot be restored: Watch must see the present Secret. The command names its files relative to another directory.
spoil_stamp(artifact("Stamp"), early)
edited("Use", use(1))
out = run("3", "-d", "proj", "build", "--no-cache", "--offline", cwd=work, tmp=".")
assert out.returncode == 0, f"Watch was built over an earlier Secret: {out.stdout}"
assert out.stdout.count("the leap cache: Proj.Stamp: building again over the present artifacts") == 1, out.stdout
assert not [p for d in (work, proj) for p in d.glob("leap-cache-evict-*")], "the command left its files"
print("baseline: a module that cannot be restored over a baseline: built again over the present artifacts")
edited("Use", use(2))
expect("then an edit above", build("after the restart"), ["Use"])
print("leap-build baseline: pass")
PY
