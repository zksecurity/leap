#!/usr/bin/env bash
# Artifacts of an earlier version (`VERSION`, leap/src/artifact.rs) in a project's set and in the user's cache: no command
# uses one. First what an earlier version leaves: its sets name another format, and the cache's index has nothing under this
# version's keys. `leap export` asks for a build, and `leap lean` and `leap build`, of the whole project or of another target,
# build the modules again. Then the worst case, in which a reader has only the artifact's own version to go by: the sets name
# this format and the index leads to the old artifacts. Each command refuses them or builds the modules again. The indexes of
# the sets are gone there: they name artifacts by their hashes, in which an earlier version's differ, and a reader takes an
# indexed file for the one it names. So are the facts of the artifacts in the cache's index, which are sealed for the format of
# the version that wrote them.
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
import json, os, shutil, struct, subprocess, sys
from pathlib import Path

leap, work = sys.argv[1], Path(sys.argv[2])
proj, cache = work / "proj", work / "home/.cache/leap"
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\nglobs = ["Proj.+"]\n')
(proj / "Proj/A.lean").write_text("theorem a : 1 = 1 := rfl\n")
(proj / "Proj/B.lean").write_text("import Proj.A\ntheorem b : 1 = 1 := a\n")
(proj / "Proj/Other.lean").write_text("theorem other : 2 = 2 := rfl\n")
(proj / "Uses.lean").write_text("import Proj.B\n#print axioms b\n")

def run(*args):
    p = subprocess.run(["leap", *args], executable=leap, cwd=proj, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return p.returncode, p.stdout

def version(artifact):
    with artifact.open("rb") as f: head = f.read(12)
    assert head[:8] == b"leapmod\0", artifact
    return struct.unpack_from("<I", head, 8)[0]

def in_set():
    """The project's modules in its set, each with its artifact's hash."""
    lines = (proj / ".lake/leap/set/modules.txt").read_text().splitlines()
    return {m: h for m, h in (l.split() for l in lines) if m.startswith("Proj.")}

def files(hashes):
    """The artifacts of these hashes in the project and in the user's cache."""
    return [Path(d) / f"{h}.oleap" for root in (proj / ".lake/leap", cache) for d, _, names in os.walk(root) for h in hashes if f"{h}.oleap" in names]

def versions():
    return {m: version(proj / f".lake/leap/set/artifacts/{h}.oleap") for m, h in in_set().items()}

def replace(file, data):
    new = file.with_name(file.name + ".new")
    new.write_bytes(data)
    os.replace(new, file)

def copy(source, target):
    """A copy of the directory that shares its artifacts, the toolchain's among them, which are only ever replaced."""
    if target.exists(): shutil.rmtree(target)
    shutil.copytree(source, target, symlinks=True, copy_function=lambda a, b: os.link(a, b) if a.endswith(".oleap") else shutil.copy2(a, b))

MODULES = {"Proj.A", "Proj.B", "Proj.Other"}
code, out = run("build", "--offline")
assert code == 0 and in_set().keys() == MODULES, out
BUILT = in_set()
[CURRENT] = set(versions().values())
assert all((cache / f"artifacts/{h}.oleap").is_file() for h in BUILT.values()), "the cache has each"
FORMAT = (proj / ".lake/leap/set/format").read_text()
code, out = run("export", "Proj.B")
assert code == 0, out[:400]
copy(proj, work / "built")
copy(cache, work / "built-cache")

def age(formats):
    """The project and cache as built, with the project's artifacts of the version before this one, and with `formats` the
    sets of another format and a cache without an index."""
    copy(work / "built", proj)
    copy(work / "built-cache", cache)
    for f in files(BUILT.values()):
        data = bytearray(f.read_bytes())
        struct.pack_into("<I", data, 8, CURRENT - 1)
        replace(f, data)
    if formats:
        for root in (proj / ".lake/leap", cache / "sets"):
            for f in root.rglob("format"): replace(f, b"0" * 64 + b"\n")
        assert (cache / "index").is_dir()
        shutil.rmtree(cache / "index")
    else:
        for root in (proj / ".lake/leap", cache):
            for f in [f for name in ("set-index.bin", "dep-digests.bin") for f in root.rglob(name)]: f.unlink()
        shutil.rmtree(cache / "set-indices", ignore_errors=True)
        entries = [(f, json.loads(f.read_text())) for f in (cache / "index").iterdir() if f.is_file()]
        assert sum("facts" in entry for _, entry in entries) >= len(MODULES)
        for f, entry in entries:
            if entry.pop("facts", None) is not None: replace(f, json.dumps(entry).encode())
    assert set(versions().values()) == {CURRENT - 1}

REFUSED = f"artifact format {CURRENT - 1}, not {CURRENT}"
for formats in (True, False):
    where = "a project of the version before" if formats else "old artifacts in a set of this format"
    age(formats)
    code, out = run("export", "Proj.B")
    assert code != 0 and ("run `leap build` first" in out if formats else REFUSED in out and any(h in out for h in BUILT.values())), f"{where}: export: {code} {out[:900]}"
    print(f"{where}: export: refused")
    for label, wanted, args in (("a file", {"Proj.A", "Proj.B"}, ("lean", "Uses.lean")), ("another target", {"Proj.Other"}, ("build", "--offline", "+Proj.Other")),
                                ("a build", MODULES, ("build", "--offline"))):
        age(formats)
        code, out = run(*args)
        assert code == 0 or not formats, f"{where}: {label}: {code} {out[:1500]}"
        if code == 0:
            assert all(f"Built {m}" in out for m in wanted), f"{where}: {label}: {out[:900]}"
            # `leap lean` builds beside the project's set, and leaves it as it is.
            if args[0] == "build":
                now = versions()
                assert (proj / ".lake/leap/set/format").read_text() == FORMAT, f"{where}: {label}: the set is still of another format"
                assert wanted <= now.keys() and set(now.values()) == {CURRENT}, f"{where}: {label}: the set has {now}\n{out[:900]}"
        else:
            assert REFUSED in out and any(h in out for h in BUILT.values()), f"{where}: {label}: {out[:1500]}"
        print(f"{where}: {label}: {'built again' if code == 0 else 'refused'}")
print("leap-build old-version: pass")
PY
