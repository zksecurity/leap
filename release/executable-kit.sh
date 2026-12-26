#!/usr/bin/env bash
# The separate download for executable builds. Check the stock installation
# used to build the kit against the exact runtime and set going into the release.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
stock=$1
release=$2
dest=$3
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
kit=$stage/kit
mkdir -p "$kit/bin" "$kit/lib/lean" "$stage/home"
cp -a "$stock"/{LICENSE,LICENSES,include} "$kit/"
# What stock's LICENSES lacks for these files, and where the GNU libraries' source is.
cp -a "$repo/release/kit-licenses" "$kit/third-party"
cp -a "$repo/release/third-party/libuv" "$kit/third-party/libuv"
cp -a "$stock"/bin/{clang,ld.lld,llvm-ar} "$kit/bin/"
cp "$(rustc --print sysroot)/lib/rustlib/$(uname -m)-unknown-linux-gnu/bin/llvm-nm" "$kit/bin/"
libs=$(LD_LIBRARY_PATH="$release/sysroot/lib/rustlib/$(uname -m)-unknown-linux-gnu/lib" ldd "$kit/bin/llvm-nm")
if [[ $libs == *"not found"* ]]; then
  echo "llvm-nm cannot run with the packaged libraries: $libs" >&2
  exit 1
fi
cp -a "$stock"/lib/{*.o,*.a,*.so*,glibc,clang} "$kit/lib/"
cp -a "$stock"/lib/lean/{libleancpp,libLean,libStd,libInit,libleanrt,libcadical,libLake,libLeanExport}.a "$kit/lib/lean/"
cd "$stage"
export HOME=$stage/home LEAP_TOOLCHAIN=$release/toolchain
patch=${stock##*---v}
echo "leanprover/lean4:v$patch" >lean-toolchain
cp "$repo/release/ExecutableFlags.lean" .
"$stock/bin/lean" --run ExecutableFlags.lean >stock.flags
"$release/bin/lean" --run ExecutableFlags.lean >leap.flags
diff -u stock.flags leap.flags
"$release/bin/leap-elab" executable-abi "$patch" "$stock" "$kit/loaders.tsv" >"$kit/abi.tsv"
diff -u "$repo/release/executable-abi/$(basename "$stock").tsv" "$kit/abi.tsv"
diff -u "$repo/release/executable-loaders/$(basename "$stock").tsv" "$kit/loaders.tsv"
python3 - "$release/metadata.json" "$kit" "$patch" <<'PYTHON'
import hashlib, json, sys
from pathlib import Path
meta, kit = map(Path, sys.argv[1:3])
identity = json.loads(meta.read_bytes())
identity.pop("executableKits", None)
identity.update(
    patch=sys.argv[3],
    abi=hashlib.sha256((kit / "abi.tsv").read_bytes()).hexdigest(),
    loaders=hashlib.sha256((kit / "loaders.tsv").read_bytes()).hexdigest(),
)
(kit / "identity.json").write_text(json.dumps(identity, indent=1) + "\n")
PYTHON
tar --sort=name --mtime="@${SOURCE_DATE_EPOCH:?}" --owner=0 --group=0 --numeric-owner -cf - kit | zstd -q -3 -T1 -o "$dest"
python3 - "$release/metadata.json" "$kit/identity.json" "$dest" <<'PYTHON'
import hashlib, json, sys
from pathlib import Path
meta, identity, archive = map(Path, sys.argv[1:])
data, kit = json.loads(meta.read_bytes()), json.loads(identity.read_bytes())
with archive.open("rb") as f:
    digest = hashlib.file_digest(f, "sha256").hexdigest()
data.setdefault("executableKits", {})[kit["patch"]] = {
    "sha256": digest,
    "abi": kit["abi"],
    "loaders": kit["loaders"],
}
meta.write_text(json.dumps(data, indent=1) + "\n")
PYTHON

# Pin direct-path compile and link flag composition against stock `lake build -v`.
python3 - "$stock" "$release" "$kit" "$stage" "$patch" <<'PYTHON'
import json, os, shlex, shutil, subprocess, sys
from pathlib import Path

stock, release, kit, stage = map(Path, sys.argv[1:5])
patch = sys.argv[5]
meta = json.loads((release / "metadata.json").read_bytes())
digest = meta["executableKits"][patch]["sha256"]

# Hardlink the kit and wrap its clang to record exact compile and link argv vectors.
spy_kit = stage / "kit-spy"
shutil.copytree(kit, spy_kit, copy_function=os.link)
clang_log = stage / "leap-clang.log"
spy_clang = spy_kit / "bin/clang"
spy_clang.unlink()
spy_clang.write_text(
    "#!/usr/bin/env bash\n"
    f"python3 -c 'import json,sys; open({json.dumps(str(clang_log))},\"a\").write(json.dumps(sys.argv[1:])+\"\\n\")' \"$@\"\n"
    f"exec {shlex.quote(str(kit / 'bin/clang'))} \"$@\"\n"
)
spy_clang.chmod(0o755)

spy_home = stage / "spy-home"
cache = spy_home / ".cache/leap/executable-kits" / digest
cache.parent.mkdir(parents=True)
cache.symlink_to(spy_kit, target_is_directory=True)

def make_proj(root: Path) -> None:
    root.mkdir(parents=True)
    (root / "lean-toolchain").write_text(f"leanprover/lean4:v{patch}\n")
    (root / "lakefile.toml").write_text(
        'name = "flagpin"\n'
        'defaultTargets = ["pin"]\n'
        'weakLeancArgs = ["-DWEAK_PKG=1"]\n'
        'moreLeancArgs = ["-DMORE_PKG=1"]\n'
        'weakLinkArgs = ["-Wl,--as-needed"]\n'
        'moreLinkArgs = ["-Wl,--no-undefined"]\n'
        '\n[[lean_lib]]\nname = "Lib"\n'
        'weakLeancArgs = ["-DWEAK_LIB=1"]\n'
        'moreLeancArgs = ["-DMORE_LIB=1"]\n'
        '\n[[lean_exe]]\nname = "pin"\nroot = "Main"\n'
        'weakLeancArgs = ["-DWEAK_EXE=1"]\n'
        'moreLeancArgs = ["-DMORE_EXE=1"]\n'
    )
    (root / "Lib.lean").write_text('def val : String := "ok"\n')
    (root / "Main.lean").write_text('import Lib\ndef main : IO Unit := IO.println val\n')

stock_ws = stage / "pin-stock"
leap_ws = stage / "pin-leap"
make_proj(stock_ws)
make_proj(leap_ws)

stock_env = {**os.environ, "HOME": str(stage / "stock-home"), "LAKE_NO_CACHE": "1", "LAKE_ARTIFACT_CACHE": "false"}
(stage / "stock-home").mkdir(exist_ok=True)
stock_out = subprocess.run(
    [str(stock / "bin/lake"), "build", "-v", "pin"],
    cwd=stock_ws, env=stock_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=True,
).stdout

leap_env = {**os.environ, "HOME": str(spy_home), "LEAP_NATIVE": "off"}
leap_res = subprocess.run(
    [str(release / "bin/leap"), "build", "--offline", "-j", "1", "pin"],
    cwd=leap_ws, env=leap_env, check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
)
assert clang_log.is_file(), f"clang spy was not invoked; leap output:\n{leap_res.stdout}"

def expand_rsp(argv: list[str], cwd: Path) -> list[str]:
    out = []
    for a in argv:
        if a.startswith("@"):
            p = Path(a[1:])
            if not p.is_absolute():
                p = cwd / p
            out.extend(shlex.split(p.read_text()))
        else:
            out.append(a)
    return out

def norm_compile(argv: list[str], root: Path) -> list[str]:
    root_s = str(root)
    out = []
    i = 0
    seen_inc = False
    while i < len(argv):
        a = argv[i]
        if a == "-o":
            out.extend(["-o", "OUT"])
            i += 2
            continue
        if a == "-I" and i + 1 < len(argv) and argv[i + 1] == f"{root_s}/include":
            if not seen_inc:
                out.extend(["-I", "ROOT/include"])
                seen_inc = True
            i += 2
            continue
        if a.endswith(".c"):
            out.append("SRC")
        else:
            out.append(a.replace(root_s, "ROOT"))
        i += 1
    return out

def norm_link(argv: list[str], root: Path) -> list[str]:
    root_s = str(root)
    out = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "-o":
            out.extend(["-o", "OUT"])
            i += 2
            continue
        if a.endswith(".c.o.export"):
            out.append("OBJ:" + Path(a).name)
        else:
            out.append(a.replace(root_s, "ROOT"))
        i += 1
    return out

def strip_pruned(argv: list[str]) -> list[str]:
    out = []
    i = 0
    while i < len(argv):
        if argv[i:i+4] == ["-Wl,--start-group", "-lleancpp", "-lLean", "-Wl,--end-group"]:
            i += 4
            continue
        if argv[i] in ("-lStd", "-lLake", "-lLeanExport"):
            i += 1
            continue
        out.append(argv[i])
        i += 1
    return out

# Parse stock `lake build -v` trace lines for clang compile and link invocations.
stock_compiles = {}
stock_link = None
for line in stock_out.splitlines():
    if "trace: .>" not in line:
        continue
    cmd_str = line.split("trace: .>", 1)[1].strip()
    toks = shlex.split(cmd_str)
    if not toks or not toks[0].endswith("/clang"):
        continue
    argv = expand_rsp(toks[1:], stock_ws)
    if "-c" in argv:
        o_idx = argv.index("-o") + 1
        stock_compiles[Path(argv[o_idx]).name] = norm_compile(argv, stock)
    else:
        stock_link = norm_link(argv, stock)

leap_compiles = {}
leap_link = None
for line in clang_log.read_text().splitlines():
    argv = expand_rsp(json.loads(line), leap_ws)
    if "-c" in argv:
        o_idx = argv.index("-o") + 1
        o_name = Path(argv[o_idx]).name.split(".tmp.")[0]
        leap_compiles[o_name] = norm_compile(argv, cache)
    else:
        leap_link = norm_link(argv, cache)

assert set(stock_compiles) == {"Lib.c.o.export", "Main.c.o.export"}, stock_compiles
assert set(leap_compiles) == set(stock_compiles), (leap_compiles.keys(), stock_compiles.keys())
for mod in sorted(stock_compiles):
    assert leap_compiles[mod] == stock_compiles[mod], (
        f"compile flags mismatch for {mod}:\n  leap : {leap_compiles[mod]}\n  stock: {stock_compiles[mod]}"
    )
assert stock_link is not None and leap_link is not None, (stock_link, leap_link)
assert leap_link == strip_pruned(stock_link), (
    f"link flags mismatch:\n  leap : {leap_link}\n  stock(pruned): {strip_pruned(stock_link)}"
)
PYTHON
