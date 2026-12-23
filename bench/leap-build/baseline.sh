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
print("leap-build baseline: pass")
PY
