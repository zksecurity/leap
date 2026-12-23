#!/usr/bin/env bash
# Artifacts in the user's cache that a build cannot use: a symbolic link out of the cache, whose kernel section the kernel
# refuses, a file cut short, one with other bytes, one that cannot be read. `leap build` makes their modules from source,
# puts what it makes at their place, and uses that the next time.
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
mkdir -p "$(dirname "$base")" "$work/proj/Proj" "$work/outside"
ln -s "$scratch/deps/leap/$name" "$base"
cp "$here/root/lean-toolchain" "$work/proj/lean-toolchain"
python3 -B - "$leap" "$work" <<'PY'
import json, os, shutil, subprocess, sys
from pathlib import Path

leap, work = sys.argv[1], Path(sys.argv[2])
proj, store, outside = work / "proj", work / "home/.cache/leap/artifacts", work / "outside"
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\nglobs = ["Proj.+"]\n')
NAMES = [f"M{i}" for i in range(6)]
for i, m in enumerate(NAMES):
    up = "".join(f"public import Proj.{x}\n" for x in NAMES[:i][-2:])
    (proj / f"Proj/{m}.lean").write_text(f"module\n{up}public theorem t{i} (n : Nat) : n + 0 = n := {f't{i - 1} n' if i else 'Nat.add_zero n'}\n")

def comment(edit):
    base = proj / "Proj/M0.lean"
    base.write_text(base.read_text().split("--")[0] + f"-- {edit}\n")

def build(edit):
    (proj / "Proj/Top.lean").write_text(f"module\npublic import Proj.M5\npublic theorem top{edit} (n : Nat) : n + 0 = n := t5 n\n")
    p = subprocess.run(["leap", "build", "--no-cache", "--offline"], executable=leap, cwd=proj, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = proj / ".lake/leap/build.log"
    assert p.returncode == 0, f"edit {edit}: exit {p.returncode}\n{p.stdout}\n{log.read_text()[-3000:] if log.exists() else ''}"
    rows = [json.loads(l) for l in (proj / ".lake/leap/build/status.jsonl").open()]
    return {r["module"][5:]: r["artifact"] for r in rows}, sorted(r["module"][5:] for r in rows if not r.get("cached")), p.stdout

def link(path):
    shutil.move(path, outside / path.name)
    path.symlink_to(outside / path.name)

def cut(path):
    data = path.read_bytes()
    path.unlink()
    path.write_bytes(data[:len(data) // 2])

def other_bytes(path):
    data = bytearray(path.read_bytes())
    data[-100] ^= 1
    path.unlink()
    path.write_bytes(data)

def unreadable(path):
    path.chmod(0)

artifacts, _, _ = build(0)
edit = 0
for label, spoil in [("a link out of the cache", link), ("cut short", cut), ("other bytes", other_bytes), ("no permission", unreadable)]:
    # A comment at M0's end leaves its artifact: M0 is built, and the kernel meets the others' sections afterwards.
    for spoiled, late in ((["M2"], False), (NAMES, False), (["M2"], True), (NAMES[1:], True)):
        edit += 1
        for m in spoiled: spoil(store / f"{artifacts[m]}.oleap")
        if late: comment(edit)
        now, built, out = build(edit)
        files = [store / f"{now[m]}.oleap" for m in spoiled]
        assert all(f.is_file() and not f.is_symlink() for f in files), f"{label}: not replaced: {files}"
        restarts = out.count("cannot be used")
        print(f"unusable-artifacts: {label}{', met late' if late else ''}: {' '.join(spoiled)}: built {' '.join(built)}, {restarts} restarts")
        assert "Top" in built and (label != "a link out of the cache" or restarts == 0), out
        edit += 1
        artifacts, built, _ = build(edit)
        assert built == ["Top"], f"{label}: built once more: {built}"
assert len(list(outside.iterdir())) > 0, "what the links named is gone"
print("leap-build unusable-artifacts: pass")
PY
