#!/usr/bin/env bash
# release/build.sh SRC SET OUT: leap's release tarball of the checkout SRC for the platform it runs on, PLATFORM
# (linux-x86_64, linux-aarch64, or darwin-aarch64), into OUT: leap-COMMIT-PLATFORM.tar.gz (COMMIT the checkout's commit, ten hex digits),
# leap-COMMIT-PLATFORM.debug, leap-kit-COMMIT-PATCH-PLATFORM.tar.zst for each Lean patch, SHA256SUMS and metadata.json. SET is
# the artifact toolchain set of that commit's LeapMeta (Lean core and LeapMeta built by leap, with cadical in bin/), the
# base every build runs on. The build names no release: release/publish.py gives it its tag when it publishes it, so a
# build serves whatever tag it is published as.
#
# Two-step mode (used when the same job builds the toolchain set before packaging so Cargo compiles `target/measure`
# once):
#   release/build.sh --build-cargo SRC CARGO_OUT
#     Starts from no `target/measure`, runs the exact `cargo build --locked --profile measure -v` build, and writes
#     CARGO_OUT/cargo-build.log and CARGO_OUT/cargo-state.json (revision, platform, recorded build environment, and
#     SHA-256 of the three binaries).
#   release/build.sh --from-cargo CARGO_OUT SRC SET OUT
#     Verifies the checkout, platform, recorded build environment, and binary SHA-256s against CARGO_OUT/cargo-state.json,
#     reuses `target/measure` and CARGO_OUT/cargo-build.log, and packages the release into OUT.
#
# The tarball's directory leap-COMMIT-PLATFORM/:
#   bin/leap          symlink to leap-elab (`bin/lean`, `bin/lake` and `bin/leanchecker` likewise); leap-elab dispatches on argv[0],
#                     finds its release root from its own executable path, and configures ELAN_HOME and LLVM tools
#   bin/leap-elab     the binary (cargo's `measure` profile: fat LTO; x86-64-v3 on x86-64, ARMv8.0-A on aarch64)
#   bin/leap-launch   version-free front (installed as ~/.leap/bin/leap and ~/.leap/front/bin/{leap,lean,lake,leanchecker}) and
#                     stub for compiled Lean executables
#   bin/leap-unpack   the standalone extractor for a published tar.zst, also shipped as a separate download
#   bin/native/       the toolchain's native library, built for this binary over SET (`leap-elab native-env`)
#   programs/         pre-built helper program artifacts (`LakeOptions` resolver and `LeapServer` LSP adapter)
#   bin/leantar       stock's, at the place under `lean --print-prefix` where Mathlib's `lake exe cache` runs it
#   toolchain/        SET, which the installation links as leap's toolchain set (~/.cache/leap/toolchains/NAME)
#   sysroot/          the LLVM tools leap compiles native code with (opt, llc, llvm-link, rust-lld and their libLLVM) of SRC's
#                     pinned Rust toolchain, found directly relative to bin/leap-elab
#   src/lean/         Lean's sources of the toolchain's version, as a stock toolchain has them
#   LICENSE, NOTICE, LICENSES, third-party/
#                     leap's license, and those of everything else in the release (release/licenses.py)
#   elan/             an empty elan installation of the toolchain, whose prefix leap gives Lake and reads nothing of
#   metadata.json     the commit, the platform, the toolchain, the artifact format (SET/format), LeapMeta's key, and the binary's
#                     build identity and toolchain set's key (buildId, baseKey: `leap-elab cache-identity`, which the
#                     binary cache's keys hash); publishing adds the tag, which `leap --version` reports
#
# Beside the tarball, OUT gets the record of the binaries' build: cargo-build.log, cargo's verbose output (its command and
# every crate's rustc invocation, the environment cargo sets for each), and build.json: the cargo command, the Rust
# toolchain (`rustc -vV`, `cargo -V`, its installed rustup components), the target and profile, the build settings the
# environment sets (named ones: the toolchain, a `RUSTC_WRAPPER` cargo runs every rustc invocation under, codegen flags,
# profile and target overrides, the C toolchain; no other variable, which may hold credentials), and each binary's
# SHA-256, GNU build-id and rustc version. The build starts from no `target/measure`, so that the log has every crate's
# invocation.
#
# Needs SRC's Rust toolchain (leap/rust-toolchain.toml) with the llvm-tools component and elan's stock toolchains for
# all patches in leap/lean-meta/lean-patches.tsv.
set -euo pipefail
os=$(uname -s)
arch=$(uname -m)
case "$os-$arch" in
  Linux-x86_64)  platform=linux-x86_64;   triple=x86_64-unknown-linux-gnu ;;
  Linux-aarch64) platform=linux-aarch64;  triple=aarch64-unknown-linux-gnu ;;
  Darwin-arm64)  platform=darwin-aarch64; triple=aarch64-apple-darwin ;;
  *) echo "release/build.sh: leap has no release for $os $arch" >&2; exit 1 ;;
esac
real_path() { python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$1"; }
rel_path() { python3 -c 'import os, sys; print(os.path.relpath(sys.argv[2], sys.argv[1]))' "$1" "$2"; }
sha256_sum() {
  if command -v sha256sum > /dev/null 2>&1; then
    sha256sum "$@"
  else
    shasum -a 256 "$@"
  fi
}
mode=full
cargo_dir=
if [ "${1:-}" = "--build-cargo" ]; then
  mode=build-cargo
  shift
  [ "$#" = 2 ] || { echo "usage: release/build.sh --build-cargo SRC CARGO_OUT" >&2; exit 1; }
  repo=$(real_path "$1")
  cargo_dir=$(real_path "$2")
elif [ "${1:-}" = "--from-cargo" ]; then
  mode=from-cargo
  shift
  [ "$#" = 4 ] || { echo "usage: release/build.sh --from-cargo CARGO_OUT SRC SET OUT" >&2; exit 1; }
  cargo_dir=$(real_path "$1")
  repo=$(real_path "$2")
  set=$(real_path "$3")
  out=$(real_path "$4")
else
  [ "$#" = 3 ] || { echo "usage: release/build.sh SRC SET OUT" >&2; exit 1; }
  repo=$(real_path "$1")
  set=$(real_path "$2")
  out=$(real_path "$3")
fi
revision=$(git -C "$repo" rev-parse HEAD)
name=leap-${revision:0:10}-$platform
[ -z "$(git -C "$repo" status --porcelain --untracked-files=no)" ] || { echo "release/build.sh: the checkout has changes" >&2; exit 1; }

if [ "$mode" != build-cargo ]; then
  # The base Lean version (REPO's leap/lean-meta/lean-toolchain) and all patches this release serves
  # (leap/lean-meta/lean-patches.tsv).
  lean_toolchain=$(cat "$repo/leap/lean-meta/lean-toolchain")
  base_lean=${lean_toolchain#leanprover/lean4:v}
  toolchain=leanprover--lean4---v$base_lean
  lean_patches=()
  while IFS= read -r patch; do
    [ -n "$patch" ] && lean_patches+=("$patch")
  done < <(awk '!/^[[:space:]]*(#|$)/ {print $1}' "$repo/leap/lean-meta/lean-patches.tsv")
  for f in format modules.txt leapmeta-key bin/cadical; do
    [ -e "$set/$f" ] || { echo "release/build.sh: $set has no $f: not an artifact toolchain set" >&2; exit 1; }
  done
  [ ! -e "$out" ] || { echo "release/build.sh: $out exists" >&2; exit 1; }
fi

stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cargo_args=(build --locked --profile measure -v --bin leap-elab --bin leap-launch --bin leap-unpack)
cd "$repo/leap"
case $platform in
  linux-x86_64)
    source pgo/profile.sh
    pgo_kernel
    profile=$(pgo_profile target)
    cpu=(RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Cprofile-use=$profile")
    ;;
  linux-aarch64 | darwin-aarch64) cpu=() ;;
esac
# The build's own settings, over the caller's environment (whose RUSTC_WRAPPER, for one, cargo applies). Its time is the
# commit's (SOURCE_DATE_EPOCH, which C sources' `__DATE__`/`__TIME__` take, mimalloc's among them), so that the
# binaries are the same bytes in every build of the commit with the recorded toolchain.
build_env=(LEAP_COMMIT="${revision:0:10}" ${cpu[@]+"${cpu[@]}"}
  SOURCE_DATE_EPOCH="$(git -C "$repo" log -1 --format=%ct "$revision")")
cargo_env_re='^(RUSTFLAGS|CARGO_ENCODED_RUSTFLAGS|CARGO_BUILD_RUSTFLAGS|CARGO_BUILD_TARGET|RUSTC|RUSTC_WRAPPER|RUSTC_WORKSPACE_WRAPPER|RUSTC_BOOTSTRAP|RUSTUP_TOOLCHAIN|CARGO_PROFILE_(MEASURE|RELEASE)_[A-Z_]+|CARGO_TARGET_((X86_64|AARCH64)_UNKNOWN_LINUX_GNU|AARCH64_APPLE_DARWIN)_(LINKER|RUSTFLAGS)|CARGO_INCREMENTAL|CC|CXX|AR|CFLAGS|CXXFLAGS|LDFLAGS|SOURCE_DATE_EPOCH|LEAP_COMMIT)$'

if [ "$mode" = from-cargo ]; then
  [ -f "$cargo_dir/cargo-build.log" ] && [ -f "$cargo_dir/cargo-state.json" ] || {
    echo "release/build.sh: $cargo_dir lacks cargo-build.log or cargo-state.json" >&2; exit 1
  }
  env "${build_env[@]}" python3 - "$cargo_dir/cargo-state.json" "$repo/leap/target/measure" "$revision" "$platform" "$cargo_env_re" <<'VERIFY'
import hashlib, json, os, re, sys
from pathlib import Path
state_path, measure_dir, revision, platform, env_re = sys.argv[1:]
state = json.loads(Path(state_path).read_text())
if state.get("revision") != revision:
    sys.exit(f"release/build.sh: cargo state revision {state.get('revision')!r} != {revision!r}")
if state.get("platform") != platform:
    sys.exit(f"release/build.sh: cargo state platform {state.get('platform')!r} != {platform!r}")
rx = re.compile(env_re)
want_env = {k: v for k, v in sorted(os.environ.items()) if rx.match(k)}
if state.get("environment") != want_env:
    sys.exit(f"release/build.sh: cargo build environment changed: recorded={state.get('environment')} current={want_env}")
bins = state.get("binaries") or {}
for b in ("leap-elab", "leap-launch", "leap-unpack"):
    p = Path(measure_dir, b)
    if not p.is_file() or p.is_symlink():
        sys.exit(f"release/build.sh: missing regular binary {p}")
    actual = hashlib.sha256(p.read_bytes()).hexdigest()
    if bins.get(b) != actual:
        sys.exit(f"release/build.sh: {p} SHA-256 changed since --build-cargo ({actual} != {bins.get(b)})")
VERIFY
  cp "$cargo_dir/cargo-build.log" "$stage/cargo-build.log"
else
  [ ! -e "$repo/leap/target/measure" ] || { echo "release/build.sh: $repo/leap/target/measure exists: the build's record needs every crate compiled" >&2; exit 1; }
  env "${build_env[@]}" cargo "${cargo_args[@]}" 2> "$stage/cargo-build.log" || { tail -40 "$stage/cargo-build.log" >&2; exit 1; }
  if [[ $platform = linux-x86_64 ]]; then
    # A crate identity change invalidates every profile symbol from that crate.
    python3 -B pgo/metadata.py "$stage/cargo-build.log" "-Cprofile-use=$profile" > "$stage/crates"
    sed -n '5,8p' pgo/training.txt | diff -u - "$stage/crates" ||
      { echo "PGO crate identities changed. Run bench/pgo.sh to retrain." >&2; exit 1; }
  fi
  if [ "$mode" = build-cargo ]; then
    [ ! -e "$cargo_dir" ] || { echo "release/build.sh: $cargo_dir exists" >&2; exit 1; }
    mkdir -p "$cargo_dir"
    cp "$stage/cargo-build.log" "$cargo_dir/cargo-build.log"
    env "${build_env[@]}" python3 - "$cargo_dir/cargo-state.json" "$repo/leap/target/measure" "$revision" "$platform" "$cargo_env_re" <<'STATE'
import hashlib, json, os, re, sys
from pathlib import Path
out, measure_dir, revision, platform, env_re = sys.argv[1:]
rx = re.compile(env_re)
Path(out).write_text(json.dumps({
    "revision": revision,
    "platform": platform,
    "environment": {k: v for k, v in sorted(os.environ.items()) if rx.match(k)},
    "binaries": {b: hashlib.sha256(Path(measure_dir, b).read_bytes()).hexdigest()
                 for b in ("leap-elab", "leap-launch", "leap-unpack")},
}, indent=1) + "\n")
STATE
    exit 0
  fi
fi
root=$stage/$name
mkdir -p "$root/bin"
for patch in "${lean_patches[@]}"; do
  mkdir -p "$root/elan/toolchains/leanprover--lean4---v$patch"
done
cp "$repo/leap/target/measure/leap-elab" "$repo/leap/target/measure/leap-launch" "$repo/leap/target/measure/leap-unpack" "$root/bin/"
if [ "$os" = Linux ]; then
  objcopy --strip-debug "$root/bin/leap-unpack"
  # Keep the symbols in the executable for backtraces. The debuglink checksum covers the compressed file.
  objcopy --only-keep-debug --compress-debug-sections=zlib "$root/bin/leap-elab" "$stage/leap-elab.debug"
  objcopy --strip-debug --add-gnu-debuglink="$stage/leap-elab.debug" "$root/bin/leap-elab"
else
  dsymutil "$root/bin/leap-elab" -o "$stage/leap-elab.dSYM"
  cp "$stage/leap-elab.dSYM/Contents/Resources/DWARF/leap-elab" "$stage/leap-elab.debug"
  strip -S "$root/bin/leap-elab" "$root/bin/leap-unpack"
  codesign --force -s - "$root/bin/leap-elab"
  codesign --force -s - "$root/bin/leap-launch"
  codesign --force -s - "$root/bin/leap-unpack"
fi
cp -a "$set" "$root/toolchain"
# The native library is keyed by the binary's content and the toolchain's images: built for the copied binary.
LEAP_TOOLCHAIN=$root/toolchain "$root/bin/leap-elab" native-env
ls "$root/bin/native/"*.so > /dev/null

# SRC's pinned Rust toolchain's (leap/rust-toolchain.toml, which applies in leap/), not the machine's default one.
host_sysroot=$(cd "$repo/leap" && rustc --print sysroot)
tools=lib/rustlib/$triple/bin
mkdir -p "$root/sysroot/$tools"
cp "$host_sysroot/$tools/opt" "$host_sysroot/$tools/llc" "$host_sysroot/$tools/llvm-link" "$host_sysroot/$tools/rust-lld" "$root/sysroot/$tools/"
# Each tool finds libLLVM through its RUNPATH/LC_RPATH, relative to itself: copy what they resolve to at the same places.
# Several RUNPATHs can name identical bytes. GNU tar preserves hard links within the archive.
libraries=()
if [ "$os" = Linux ]; then
  for tool in opt llc llvm-link rust-lld; do
    resolved=$(ldd "$host_sysroot/$tools/$tool" | awk '/libLLVM/ {print $3}')
    while read -r lib; do
      [ -n "$lib" ] || continue
      rel=$(rel_path "$host_sysroot" "$(dirname "$lib")")/$(basename "$lib")
      dest=$root/sysroot/$rel
      [ ! -e "$dest" ] || continue
      mkdir -p "$(dirname "$dest")"
      for other in ${libraries[@]+"${libraries[@]}"}; do
        if cmp -s "$lib" "$other"; then
          ln "$other" "$dest"
          continue 2
        fi
      done
      cp -L "$lib" "$dest"
      libraries+=("$dest")
    done <<< "$resolved"
  done
  for tool in opt llc llvm-link rust-lld; do
    tool_libs=$(ldd "$root/sysroot/$tools/$tool")
    ! grep -q 'not found' <<< "$tool_libs" || { echo "release/build.sh: $tool misses a library" >&2; exit 1; }
  done
else
  for tool in opt llc llvm-link rust-lld; do
    resolved=$(otool -L "$host_sysroot/$tools/$tool" | awk '/libLLVM/ {print $1}')
    while read -r entry; do
      [ -n "$entry" ] || continue
      libname=$(basename "$entry")
      lib=
      for cand in "$host_sysroot/lib/rustlib/$triple/lib/$libname" "$host_sysroot/lib/$libname"; do
        if [ -e "$cand" ]; then
          lib=$cand
          break
        fi
      done
      [ -n "$lib" ] || { echo "release/build.sh: cannot locate $entry for $tool" >&2; exit 1; }
      rel=$(rel_path "$host_sysroot" "$(dirname "$lib")")/$(basename "$lib")
      dest=$root/sysroot/$rel
      [ ! -e "$dest" ] || continue
      mkdir -p "$(dirname "$dest")"
      for other in ${libraries[@]+"${libraries[@]}"}; do
        if cmp -s "$lib" "$other"; then
          ln "$other" "$dest"
          continue 2
        fi
      done
      cp -L "$lib" "$dest"
      libraries+=("$dest")
    done <<< "$resolved"
  done
  "$root/sysroot/$tools/opt" --version > /dev/null
  "$root/sysroot/$tools/llc" --version > /dev/null
  "$root/sysroot/$tools/llvm-link" --version > /dev/null
  "$root/sysroot/$tools/rust-lld" -flavor darwin --version > /dev/null
fi

# The commands (release/commands.txt): symlinks to bin/leap-elab, which dispatches on argv[0] and resolves its own
# release root (bundled elan/, sysroot/, toolchain/, src/lean/).
cp "$repo/release/commands.txt" "$root/commands.txt"
while IFS= read -r command; do
  case $command in ''|'#'*) continue ;; esac
  ln -s leap-elab "$root/bin/$command"
done < "$repo/release/commands.txt"
# Mathlib's cache tool takes leantar from the toolchain it runs in, by its prefix.
cp "${ELAN_HOME:-$HOME/.elan}/toolchains/$toolchain/bin/leantar" "$root/bin/leantar"
"$("$root/bin/lean" --print-prefix)/bin/leantar" --version
# Lean's own sources, where a toolchain has them (src/lean), for editors' go-to-definition into Init, Std and Lean: the
# build machine's stock toolchain of the same version.
mkdir -p "$root/src"
cp -a "${ELAN_HOME:-$HOME/.elan}/toolchains/$toolchain/src/lean" "$root/src/lean"

# The license texts of what the release ships, and their inventory for the record: publishing refuses a build that lacks one.
python3 -B "$repo/release/licenses.py" "$repo" "${ELAN_HOME:-$HOME/.elan}/toolchains/$toolchain" "$root" "$platform" > "$stage/licenses.json"

# Pre-build `LakeOptions` (workspace resolver) and `LeapServer` (LSP adapter) over this release's toolchain so
# first-run `leap build` and `lake serve` materialize their sets without compiling from source.
mkdir -p "$stage/home"
HOME=$stage/home LEAP_TOOLCHAIN=$root/toolchain "$root/bin/leap-elab" bundle-programs "$root/programs"

# What the binary's keys in the release server's cache hash besides a package's own (release/cache-key.py reads them).
LEAP_TOOLCHAIN=$root/toolchain "$root/bin/leap-elab" cache-identity > "$stage/identity.json"
python3 - "$root/metadata.json" "$revision" "$platform" "$set" "$lean_toolchain" "$stage/identity.json" "${lean_patches[@]}" <<'META'
import json, sys
from pathlib import Path
out, revision, platform, set_, toolchain, identity, *patches = sys.argv[1:]
s = Path(set_)
Path(out).write_text(json.dumps({
    "revision": revision,
    "platform": platform,
    "toolchain": toolchain,
    "patches": patches,
    "artifactFormat": (s / "format").read_text().strip(),
    "leapmetaKey": (s / "leapmeta-key").read_text().strip(),
    **json.loads(Path(identity).read_text()),
}, indent=1) + "\n")
META

# The build's record: the binaries as the tarball has them, and what made them.
(cd "$repo/leap" && rustc -vV > "$stage/rustc-vV" && cargo -V > "$stage/cargo-V" &&
  rustup component list --installed > "$stage/rustup-components")
env "${build_env[@]}" python3 - "$stage/build.json" "$repo/leap" "$root/bin" "$stage" "$platform" "$cargo_env_re" "${cargo_args[@]}" <<'RECORD'
import hashlib, json, os, re, subprocess, sys, tomllib, zlib
from pathlib import Path
out, elab, bin_, stage, platform, env_re, *cargo_args = sys.argv[1:]
rustc = dict(l.split(': ', 1) for l in Path(stage, 'rustc-vV').read_text().splitlines()[1:] if ': ' in l)
rustc['version'] = Path(stage, 'rustc-vV').read_text().splitlines()[0]
# The toolchain's installed components: one present or not changes what the build embeds (rust-src, the paths of the
# standard library's sources in debug info).
rustc['components'] = Path(stage, 'rustup-components').read_text().split()
profiles = tomllib.loads(Path(elab, 'Cargo.toml').read_text())['profile']
# `measure` and what it inherits from Cargo.toml (`release`; cargo's own defaults beneath are the toolchain's).
profile = {'measure': profiles['measure'], 'release': profiles.get('release', {})}
# The environment's settings of the build, where set, by name: the toolchain and wrappers, codegen flags, the profile and
# target overrides cargo reads, the C toolchain build scripts use, and the release's own. Nothing else of the environment
# is recorded (it may hold credentials, such as cargo's registry tokens).
read = re.compile(env_re)
is_darwin = platform.startswith('darwin-')
def build_id(path):
    if is_darwin:
        out_uuid = subprocess.run(['dwarfdump', '--uuid', path], capture_output=True, text=True, check=True).stdout
        return re.search(r'UUID: ([0-9A-Fa-f-]+)', out_uuid).group(1).replace('-', '').lower()
    notes = subprocess.run(['readelf', '-n', path], capture_output=True, text=True, check=True).stdout
    return re.search(r'Build ID: ([0-9a-f]+)', notes).group(1)
def binary_record(path):
    data = path.read_bytes()
    if is_darwin:
        m = re.search(rb'(rustc version [^\x00\n]*)', data)
        rustc_ver = m.group(1).decode('utf-8', errors='replace').strip() if m else rustc['version']
    else:
        comment = subprocess.run(['readelf', '-p', '.comment', path], capture_output=True, text=True, check=True).stdout
        rustc_ver = re.search(r'(rustc version [^\n]*)', comment).group(1).strip()
    return {'sha256': hashlib.sha256(data).hexdigest(), 'size': len(data),
            'buildId': build_id(path),
            'rustc': rustc_ver}
binaries = {b: binary_record(Path(bin_, b)) for b in ['leap-elab', 'leap-launch', 'leap-unpack']}
debug = Path(stage, 'leap-elab.debug')
data = debug.read_bytes()
debug_id = build_id(debug)
if is_darwin:
    sections = subprocess.run(['otool', '-l', debug], capture_output=True, text=True, check=True).stdout
    if '__debug_info' not in sections or '__debug_line' not in sections:
        sys.exit('leap-elab.debug lacks debug information')
    if debug_id != binaries['leap-elab']['buildId']:
        sys.exit('leap-elab.debug UUID does not match leap-elab')
else:
    sections = subprocess.run(['readelf', '-SW', debug], capture_output=True, text=True, check=True).stdout
    if '.debug_info ' not in sections or '.debug_line ' not in sections:
        sys.exit('leap-elab.debug lacks debug information')
    link = Path(stage, 'debuglink')
    subprocess.run(['objcopy', '--dump-section', f'.gnu_debuglink={link}', Path(bin_, 'leap-elab'), Path(stage, 'check')], check=True)
    if debug_id != binaries['leap-elab']['buildId'] or link.read_bytes() != b'leap-elab.debug\0' + zlib.crc32(data).to_bytes(4, 'little'):
        sys.exit('leap-elab.debug does not match leap-elab')
extra = {}
if platform == "linux-x86_64":
    sha, compiler, commit, host, *_ = Path(elab, "pgo/training.txt").read_text().splitlines()
    mismatches = Path(stage, "cargo-build.log").read_text().count("function control flow change detected (hash mismatch)")
    print(f"PGO {sha} trained at {commit} for {host}, {mismatches} function hash mismatches")
    os.environ['RUSTFLAGS'] = os.environ['RUSTFLAGS'].replace(elab + '/target/', 'target/')
    extra['pgo'] = {'sha256': sha, 'revision': commit, 'host': host, 'hashMismatches': mismatches}
Path(out).write_text(json.dumps({
    **extra,
    'cargo': {'directory': elab, 'command': ['cargo', *cargo_args], 'version': Path(stage, 'cargo-V').read_text().strip()},
    'rustc': rustc,
    'target': rustc['host'],
    'profile': profile,
    'environment': {k: v for k, v in sorted(os.environ.items()) if read.match(k)},
    'binaries': binaries,
    'licenses': json.loads(Path(stage, 'licenses.json').read_text()),
    'debug': {'sha256': hashlib.sha256(data).hexdigest(), 'size': len(data), 'buildId': debug_id},
}, indent=1) + '\n')
RECORD

kits=()
for patch in "${lean_patches[@]}"; do
  kit=leap-kit-${revision:0:10}-$patch-$platform.tar.zst
  kits+=("$kit")
  stock=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v$patch
  env "${build_env[@]}" bash "$repo/release/executable-kit.sh" "$stock" "$root" "$stage/$kit"
done
for i in "${!kits[@]}"; do
  bash "$repo/release/test-executable.sh" "$root" "$stage/${kits[i]}" "${lean_patches[i]}"
done
mkdir -p "$out"
for kit in "${kits[@]}"; do mv "$stage/$kit" "$out/"; done
COPYFILE_DISABLE=1 tar -C "$stage" -czf "$out/$name.tar.gz" "$name"
cp "$root/metadata.json" "$stage/build.json" "$stage/cargo-build.log" "$out/"
cp "$stage/leap-elab.debug" "$out/$name.debug"
(cd "$out" && sha256_sum "$name.tar.gz" "$name.debug" "${kits[@]}" > SHA256SUMS)
echo "release/build.sh: $out/$name.tar.gz ($(du -h "$out/$name.tar.gz" | cut -f1))"
