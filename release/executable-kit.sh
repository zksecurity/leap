#!/usr/bin/env bash
# The separate download for executable builds. Check the stock installation
# used to build the kit against the exact runtime and set going into the release.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
stock=$(cd "$1" && pwd -P)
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
os=$(uname -s)
arch=$(uname -m)
if [[ $os == Darwin ]]; then
  [[ $arch == arm64 ]] || { echo "unsupported macOS architecture: $arch" >&2; exit 1; }
  rust_triple=aarch64-apple-darwin
  cp -a "$stock"/bin/{clang,ld64.lld,llvm-ar} "$kit/bin/"
  cp "$(rustc --print sysroot)/lib/rustlib/$rust_triple/bin/llvm-nm" "$kit/bin/"
  if ! DYLD_LIBRARY_PATH="$release/sysroot/lib/rustlib/$rust_triple/lib" "$kit/bin/llvm-nm" --version >/dev/null 2>&1; then
    echo "llvm-nm cannot run with the packaged libraries" >&2
    exit 1
  fi
  cp -a "$stock"/lib/{*.a,*.dylib,libc,clang} "$kit/lib/"
  # Leave Apple's SDK stub out of the kit; Leap links against the user's macOS SDK via xcrun.
  rm -f "$kit/lib/libc/libSystem.tbd"
  if find "$kit" -name '*.tbd' | grep -q .; then
    echo "unexpected Apple SDK stub in kit:" >&2
    find "$kit" -name '*.tbd' >&2
    exit 1
  fi
else
  rust_triple=${arch}-unknown-linux-gnu
  cp -a "$stock"/bin/{clang,ld.lld,llvm-ar} "$kit/bin/"
  cp "$(rustc --print sysroot)/lib/rustlib/$rust_triple/bin/llvm-nm" "$kit/bin/"
  libs=$(LD_LIBRARY_PATH="$release/sysroot/lib/rustlib/$rust_triple/lib" ldd "$kit/bin/llvm-nm")
  if [[ $libs == *"not found"* ]]; then
    echo "llvm-nm cannot run with the packaged libraries: $libs" >&2
    exit 1
  fi
  cp -a "$stock"/lib/{*.o,*.a,*.so*,glibc,clang} "$kit/lib/"
fi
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
if [[ $os == Darwin ]]; then
  python3 - "$stage/kit" "${SOURCE_DATE_EPOCH:?}" "$dest" <<'PYTHON'
import os, subprocess, sys, tarfile
from pathlib import Path

root, epoch, dest = Path(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
entries = [root]
for dirpath, dirnames, filenames in os.walk(root):
    dirnames.sort()
    filenames.sort()
    base = Path(dirpath)
    for name in dirnames:
        entries.append(base / name)
    for name in filenames:
        entries.append(base / name)
entries.sort(key=lambda p: p.relative_to(root.parent).as_posix())

with subprocess.Popen(["zstd", "-q", "-3", "-T1", "-o", dest], stdin=subprocess.PIPE) as zstd:
    assert zstd.stdin is not None
    with tarfile.open(fileobj=zstd.stdin, mode="w|") as tar:
        for path in entries:
            info = tar.gettarinfo(path, arcname=path.relative_to(root.parent).as_posix())
            info.uid = 0
            info.gid = 0
            info.uname = ""
            info.gname = ""
            info.mtime = epoch
            if info.isfile():
                with path.open("rb") as f:
                    tar.addfile(info, f)
            else:
                tar.addfile(info)
    zstd.stdin.close()
    if zstd.wait() != 0:
        sys.exit(zstd.returncode)
PYTHON
else
  tar --sort=name --mtime="@${SOURCE_DATE_EPOCH:?}" --owner=0 --group=0 --numeric-owner -cf - kit | zstd -q -3 -T1 -o "$dest"
fi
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

# Hardlink the kit and wrap its clang and ld.lld to record exact compile and link argv vectors.
spy_kit = stage / "kit-spy"
shutil.copytree(kit, spy_kit, copy_function=os.link)
clang_log = stage / "leap-clang.log"
lld_log = stage / "leap-lld.log"
spy_clang = spy_kit / "bin/clang"
spy_clang.unlink()
spy_clang.write_text(
    "#!/usr/bin/env bash\n"
    f"python3 -c 'import json,sys; open({json.dumps(str(clang_log))},\"a\").write(json.dumps(sys.argv[1:])+\"\\n\")' \"$@\"\n"
    f"exec {shlex.quote(str(kit / 'bin/clang'))} \"$@\"\n"
)
spy_clang.chmod(0o755)
spy_lld = spy_kit / "bin/ld.lld"
if sys.platform != "darwin" and spy_lld.exists():
    spy_lld.unlink()
    spy_lld.write_text(
        "#!/usr/bin/env bash\n"
        f"python3 -c 'import json,sys; open({json.dumps(str(lld_log))},\"a\").write(json.dumps(sys.argv[1:])+\"\\n\")' \"$@\"\n"
        f"exec {shlex.quote(str(kit / 'bin/ld.lld'))} \"$@\"\n"
    )
    spy_lld.chmod(0o755)

spy_home = stage / "spy-home"
cache = spy_home / ".cache/leap/executable-kits" / digest
cache.parent.mkdir(parents=True)
cache.symlink_to(spy_kit, target_is_directory=True)

def make_proj(root: Path) -> None:
    root.mkdir(parents=True)
    (root / "lean-toolchain").write_text(f"leanprover/lean4:v{patch}\n")
    weak_link = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--as-needed"
    more_link = "-Wl,-headerpad_max_install_names" if sys.platform == "darwin" else "-Wl,--no-undefined"
    (root / "lakefile.toml").write_text(
        'name = "flagpin"\n'
        'defaultTargets = ["pin"]\n'
        'weakLeancArgs = ["-DWEAK_PKG=1"]\n'
        'moreLeancArgs = ["-DMORE_PKG=1"]\n'
        f'weakLinkArgs = ["{weak_link}"]\n'
        f'moreLinkArgs = ["{more_link}"]\n'
        '\n[[lean_lib]]\nname = "Lib"\n'
        'weakLeancArgs = ["-DWEAK_LIB=1"]\n'
        'moreLeancArgs = ["-DMORE_LIB=1"]\n'
        '\n[[lean_exe]]\nname = "pin"\nroot = "Main"\n'
        'weakLeancArgs = ["-DWEAK_EXE=1"]\n'
        'moreLeancArgs = ["-DMORE_EXE=1"]\n'
    )
    (root / "Lib.lean").write_text(
        '@[extern c inline "(#1 + WEAK_PKG + MORE_PKG + WEAK_LIB + MORE_LIB)"]\n'
        'opaque cAdd (x : UInt64) : UInt64\n'
        'def val : String := s!"ok {cAdd 42}"\n'
    )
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
            out.append("OBJ:" + Path(a).name[:-len(".c.o.export")])
        elif a.endswith(".llvm.o"):
            out.append("OBJ:" + Path(a).name[:-len(".llvm.o")])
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
        if sys.platform == "darwin" and argv[i] in ("-lleancpp", "-lLean"):
            i += 1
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
    while toks and "=" in toks[0] and not toks[0].startswith("/"):
        toks.pop(0)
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
assert set(leap_compiles) == {"Lib.llvm.shim.bc"}, (
    f"expected clang -emit-llvm -c only for Lib's inline-C shim, got {sorted(leap_compiles)}"
)
for flag in ("-emit-llvm", "-DWEAK_PKG=1", "-DMORE_PKG=1", "-DWEAK_LIB=1", "-DMORE_LIB=1"):
    assert flag in leap_compiles["Lib.llvm.shim.bc"], (
        f"missing {flag} in shim compile flags: {leap_compiles['Lib.llvm.shim.bc']}"
    )
pin_out = subprocess.run([str(leap_ws / ".lake/build/bin/pin")], check=True, capture_output=True, text=True).stdout.strip()
assert pin_out == "ok 46", f"unexpected pin output: {pin_out!r}"
assert stock_link is not None, stock_link
if sys.platform == "darwin":
    assert leap_link is not None, (stock_link, leap_link)
    sdk = subprocess.run(["/usr/bin/xcrun", "--show-sdk-path"], capture_output=True, text=True, check=True).stdout.strip()
    sdk_lib = f"{sdk}/usr/lib"
    found = [i for i in range(len(leap_link) - 1) if leap_link[i] == "-L" and leap_link[i + 1] == sdk_lib]
    assert len(found) == 1, f"expected -L {sdk_lib} once in macOS link flags: {leap_link}"
    idx = found[0]
    leap_link_cmp = leap_link[:idx] + leap_link[idx + 2:]
    assert leap_link_cmp == strip_pruned(stock_link), (
        f"link flags mismatch:\n  leap : {leap_link_cmp}\n  stock(pruned): {strip_pruned(stock_link)}"
    )
else:
    # Default Linux link invokes `kit/bin/ld.lld` directly with the exact argv that `kit/bin/clang -###` produces.
    assert leap_link is None, f"expected direct ld.lld link without clang driver, got clang link: {leap_link}"
    assert lld_log.is_file(), "ld.lld spy was not invoked on default Linux link"
    lld_lines = [expand_rsp(json.loads(line), leap_ws) for line in lld_log.read_text().splitlines() if line.strip()]
    assert len(lld_lines) == 1, f"expected 1 direct ld.lld link invocation, got {len(lld_lines)}: {lld_lines}"
    leap_lld = norm_link(lld_lines[0], cache)

    for obj_name in ("Main.llvm.o", "Lib.llvm.o"):
        (stage / obj_name).touch()
    expected_clang_argv = [
        str(stage / "pin-out") if a == "OUT"
        else str(stage / (a[4:] + ".llvm.o")) if a.startswith("OBJ:")
        else a.replace("ROOT", str(cache))
        for a in strip_pruned(stock_link)
    ]
    probe = subprocess.run(
        [str(kit / "bin/clang"), "-###", *expected_clang_argv],
        check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    probe_lld = None
    for line in probe.stderr.splitlines():
        toks = shlex.split(line) if "ld.lld" in line else []
        if toks and Path(toks[0]).name == "ld.lld":
            probe_lld = norm_link([a.replace(str(kit), str(cache)) for a in toks[1:]], cache)
    assert probe_lld is not None, f"clang -### did not emit ld.lld invocation:\n{probe.stderr}"
    def strip_out(argv: list[str]) -> list[str]:
        idx = argv.index("-o")
        assert idx + 1 < len(argv) and argv[idx + 1] == "OUT", argv
        return argv[:idx] + argv[idx + 2:]
    assert strip_out(leap_lld) == strip_out(probe_lld), (
        f"direct ld.lld flags mismatch against clang -###:\n  leap : {strip_out(leap_lld)}\n  clang: {strip_out(probe_lld)}"
    )

    # Forced clang fallback (`LIBRARY_PATH`) must still match stock's pruned clang link flags verbatim.
    clang_log.unlink()
    fallback_env = {**leap_env, "LIBRARY_PATH": "/nonexistent"}
    subprocess.run(
        [str(release / "bin/leap"), "build", "--offline", "-j", "1", "pin"],
        cwd=leap_ws, env=fallback_env, check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    assert clang_log.is_file(), "clang fallback spy was not invoked under LIBRARY_PATH"
    fb_link = None
    for line in clang_log.read_text().splitlines():
        argv = expand_rsp(json.loads(line), leap_ws)
        if "-c" not in argv:
            fb_link = norm_link(argv, cache)
    assert fb_link == strip_pruned(stock_link), (
        f"clang fallback link flags mismatch:\n  leap : {fb_link}\n  stock(pruned): {strip_pruned(stock_link)}"
    )
PYTHON
