#!/usr/bin/env bash
# Artifacts in the user's cache that a build cannot use: a symbolic link out of the cache, whose kernel section the kernel
# refuses, a file cut short, one with other bytes, one that cannot be read. `leap build` makes their modules from source,
# puts what it makes at their place, and uses that the next time. The same where the damaged file is also in a set, the
# workspace's for `leap lean` and the editor or the dependencies', and where the project is on another filesystem than the
# cache, so that a build copies artifacts.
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
import fcntl, json, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path

binary, work = sys.argv[1], Path(sys.argv[2])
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
    p = subprocess.run(["leap", "build", "--no-cache", "--offline"], executable=binary, cwd=proj, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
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
    for spoiled, late in ((NAMES, False), (["M2"], True)) + (((["M2"], False), (NAMES[1:], True)) if spoil is link else ()):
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

# The same file in the user's cache and in a set, damaged where it is.
def given_up(out):
    return out.count("building it from source")

def in_place(path):
    with path.open("r+b") as f:
        f.seek(-100, os.SEEK_END)
        byte = f.read(1)
        f.seek(-1, os.SEEK_CUR)
        f.write(bytes([byte[0] ^ 1]))

def kernel_in_place(path):
    """One byte of the kernel section, which the directory at the header's end places: 56 bytes for each section."""
    data = path.read_bytes()
    num = lambda at, n: int.from_bytes(data[at:at + n], "little")
    end = num(12, 4)
    count = next(c for c in range(1, 10) if num(end - c * 56 - 8, 4) == c)
    at = next(num(e + 8, 8) for e in range(end - count * 56, end, 56) if num(e, 4) == 5)
    with path.open("r+b") as f:
        f.seek(at + 40)
        f.write(bytes([data[at + 40] ^ 1]))

def cut_in_place(path):
    os.truncate(path, path.stat().st_size // 2)

def cut_to_a_page(path):
    """What builds prepared from the artifact places its sections past the file's end."""
    os.truncate(path, 4096)

def leap(*args, cwd=proj, home=None, **env):
    p = subprocess.run(["leap", *args], executable=binary, cwd=cwd, env=dict(os.environ, **({"HOME": str(home)} if home else {}), **env), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert p.returncode == 0, f"leap {' '.join(args)}: exit {p.returncode}\n{p.stdout[-3000:]}"
    return p.stdout

def forget_kernel_images():
    """The kernel's images alone: what else builds prepared says where the artifacts' sections are."""
    images = list((work / "home/.cache/leap").rglob("kernel.image"))
    assert images, "no kernel image"
    for p in images: p.unlink()

def forget_nothing(): pass

def forget_images():
    """What builds prepared from the artifacts: the next one reads them."""
    for d in (work / "home/.cache/leap").iterdir():
        if d.name not in ("artifacts", "index", "modules", "partial", "sets", "ws-sets", "toolchains", "prepared"): shutil.rmtree(d) if d.is_dir() else d.unlink()

for label, spoil in [("no permission", unreadable), ("cut short", cut_in_place), ("other bytes", in_place)]:
    shutil.rmtree(proj / ".lake/leap/set", ignore_errors=True)
    leap("build", "--no-cache", "--offline", LEAP_EXACT_SET="1")
    linked = [d / f"{artifacts['M2']}.oleap" for d in (store, proj / ".lake/leap/set/artifacts")]
    assert linked[0].samefile(linked[1]), "the workspace's set has a file of its own"
    good = linked[0].read_bytes()
    forget_images()
    spoil(linked[0])
    (proj / "Use.lean").write_text(f"module\nimport Proj.M5\n-- {label}\nexample : 1 + 0 = 1 := t5 1\n")
    out = leap("lean", "Use.lean")
    leap("build", "--no-cache", "--offline", LEAP_EXACT_SET="1")
    assert all(f.read_bytes() == good for f in linked), f"{label}: the damaged file stays: {out}"
    print(f"unusable-artifacts: {label}, in the workspace's set: {given_up(out)} given up")

# An artifact that leaves the cache between the build that takes it from there and the set that links it.
def leave_before_set(edit):
    """Hold the set's lock until the build has M2's row, and take M2's artifact away meanwhile."""
    if edit: (proj / "Proj/Top.lean").write_text(f"module\npublic import Proj.M5\npublic theorem late{edit} (n : Nat) : n + 0 = n := t5 n\n")
    shutil.rmtree(proj / ".lake/leap/set")
    gone = store / f"{artifacts['M2']}.oleap"
    good = gone.read_bytes()
    with (proj / ".lake/leap/.set.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        p = subprocess.Popen(["leap", "build", "--no-cache", "--offline"], executable=binary, cwd=proj, env=dict(os.environ, LEAP_EXACT_SET="1"), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        until = time.monotonic() + 60
        def taken():
            rows = [f.read_text() for f in (proj / ".lake/leap").glob("build-*/status.jsonl")]
            return any('"Proj.M2"' in r and '"Proj.Top"' in r for r in rows)
        while not taken():
            assert p.poll() is None and time.monotonic() < until, f"the build did not come to the set: {p.communicate()[0] if p.poll() is not None else 'still running'}"
            time.sleep(0.01)
        gone.unlink()
    out = p.communicate(timeout=120)[0]
    assert p.returncode == 0 and "Built Proj.M2" in out, f"exit {p.returncode}\n{out}"
    assert gone.read_bytes() == good and (proj / f".lake/leap/set/artifacts/{gone.name}").read_bytes() == good, out

for edit in (0, 1): leave_before_set(edit)
print("unusable-artifacts: gone before the set links it: all cached, one built")

# A dependency's module. A build takes the bytes of a set's artifacts as they are, but the kernel checks its own section.
dep = work / "dep"
(dep / "Dep").mkdir(parents=True)
shutil.copy(proj / "lean-toolchain", dep)
(dep / "lakefile.toml").write_text('name = "dep"\n[[lean_lib]]\nname = "Dep"\nglobs = ["Dep.+"]\n')
for i in range(3):
    (dep / f"Dep/D{i}.lean").write_text("module\n" + (f"public import Dep.D{i - 1}\n" if i else "") + f"public theorem d{i} (n : Nat) : n + 0 = n := {f'd{i - 1} n' if i else 'Nat.add_zero n'}\n")
user = work / "user"
(user / "User").mkdir(parents=True)
shutil.copy(proj / "lean-toolchain", user)
(user / "lakefile.toml").write_text('name = "user"\ndefaultTargets = ["User"]\n[[require]]\nname = "dep"\npath = "../dep"\n[[lean_lib]]\nname = "User"\nglobs = ["User.+"]\n')
def use(k):
    (user / "User/U.lean").write_text(f"module\npublic import Dep.D2\npublic theorem u{k} (n : Nat) : n + 0 = n := d2 n\n")
use(0)
leap("build", "--no-cache", cwd=user)
sets = lambda h: [p for root in ("sets", "ws-sets") for p in (work / "home/.cache/leap" / root).glob(f"*/artifacts/{h}.oleap")]
for k, (label, spoil, forget) in enumerate([("no permission", unreadable, forget_images), ("cut short", cut_in_place, forget_images),
        ("cut short, without the kernel's image", cut_in_place, forget_kernel_images), ("cut to a page, with all that builds prepared", cut_to_a_page, forget_nothing),
        ("another kernel section", kernel_in_place, forget_images)]):
    # Sets that link to the cache's files, as a build writes them.
    for root in ("sets", "ws-sets"): shutil.rmtree(work / "home/.cache/leap" / root, ignore_errors=True)
    use(10 * k)
    leap("build", "--no-cache", "--offline", cwd=user)
    hashes = [p.stem for p in store.iterdir() if p.suffix == ".oleap" and b"Dep.D1" in p.read_bytes()[:4000] and sets(p.stem)]
    files = [f for h in hashes for f in [store / f"{h}.oleap", *sets(h)]]
    assert files and all(f.samefile(store / f.name) for f in files), "the sets have files of their own"
    good = {f: f.read_bytes() for f in files}
    forget()
    for h in hashes: spoil(store / f"{h}.oleap")
    for edit in (1, 2):
        use(10 * k + edit)
        out = leap("build", "--no-cache", "--offline", cwd=user)
        print(f"unusable-artifacts: {label}, in a dependency's set, edit {edit}: {given_up(out)} given up")
    left = [f for f, b in good.items() if f.exists() and (not os.access(f, os.R_OK) or f.read_bytes() != b)]
    assert not left, f"{label}: damaged files stay: {left}"

# The user's cache on another filesystem than the project, which gets copies: an unchanged build, all of it cached.
shm = Path("/dev/shm")
if shm.is_dir() and os.access(shm, os.W_OK) and shm.stat().st_dev != work.stat().st_dev:
    home = Path(tempfile.mkdtemp(dir=shm))
    try:
        (home / ".cache/leap/toolchains").mkdir(parents=True)
        for t in (work / "home/.cache/leap/toolchains").iterdir(): (home / ".cache/leap/toolchains" / t.name).symlink_to(os.readlink(t))
        shutil.rmtree(proj / ".lake")
        leap("build", "--no-cache", "--offline", home=home)
        unreadable(home / f".cache/leap/artifacts/{artifacts['M2']}.oleap")
        out = leap("build", "--no-cache", "--offline", home=home)
        print(f"unusable-artifacts: no permission, on another filesystem: {given_up(out)} given up")
        # First read as a set takes it: a set made afresh, and one brought up to date with what a build of the same project
        # elsewhere put in the cache.
        kept = proj / f".lake/leap/set/artifacts/{artifacts['M2']}.oleap"
        good = kept.read_bytes()
        shutil.rmtree(proj / ".lake/leap/set")
        unreadable(home / f".cache/leap/artifacts/{kept.name}")
        out = leap("build", "--no-cache", "--offline", home=home)
        assert given_up(out) == 1 and kept.read_bytes() == good, out
        other = work / "other"
        shutil.copytree(proj, other, symlinks=True)
        with (proj / "Proj/M3.lean").open("a") as f: f.write("public theorem also (n : Nat) : n + 0 = n := t3 n\n")
        leap("build", "--no-cache", "--offline", home=home)
        shutil.copy(proj / "Proj/M3.lean", other / "Proj/M3.lean")
        m3 = next(r["artifact"] for r in map(json.loads, (proj / ".lake/leap/build/status.jsonl").open()) if r["module"] == "Proj.M3")
        unreadable(home / f".cache/leap/artifacts/{m3}.oleap")
        out = leap("build", "--no-cache", "--offline", cwd=other, home=home)
        assert given_up(out) == 1 and os.access(other / f".lake/leap/set/artifacts/{m3}.oleap", os.R_OK), out
        print("unusable-artifacts: no permission, on another filesystem, first read for a set: made afresh, brought up to date")
    finally:
        shutil.rmtree(home)
print("leap-build unusable-artifacts: pass")
PY
