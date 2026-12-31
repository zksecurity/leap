#!/usr/bin/env bash
# End-to-end Linux native executable test suite for PR checks: builds a minimal release layout and
# executable kit from the branch's pinned stock Lean, pins link/shim flag composition via
# `release/executable-kit.sh`, and runs `release/test-executable.sh`.
set -euo pipefail
[ "$(uname -s)" = Linux ] || exit 0
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=${LEAP_BIN:-$repo/leap/target/release/leap-elab}
if [ -n "${LEAP_TOOLCHAIN:-}" ]; then
  toolchain=$LEAP_TOOLCHAIN
else
  name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
  [[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
  toolchain=$scratch/deps/leap/$name
fi
[ -f "$toolchain/modules.txt" ] || { echo "executable: missing toolchain set $toolchain" >&2; exit 2; }
native_dir=$(dirname "$leap")/native
ls "$native_dir"/*.so > /dev/null 2>&1 || { echo "executable: missing native .so in $native_dir" >&2; exit 2; }
launch=$(dirname "$leap")/leap-launch
[ -x "$launch" ] || { echo "executable: missing leap-launch beside $leap" >&2; exit 2; }

export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
export RUSTUP_TOOLCHAIN=$(cd "$repo/leap" && rustup show active-toolchain | cut -d' ' -f1)
unset LEAP_BUILD_CACHE LEAP_RUN_CACHE_DIR LEAP_LEAN_PATH LEAN_PATH LEAP_NATIVE

stock=$ELAN_HOME/toolchains/$LEAN_ELAN
[ -d "$stock" ] || { echo "executable: missing stock Lean toolchain $stock" >&2; exit 2; }
stock=$(cd "$stock" && pwd -P)
patch=${stock##*---v}
lean_toolchain=$(cat "$repo/leap/lean-meta/lean-toolchain")
arch=$(uname -m)
platform=linux-$arch
sysroot=$(cd "$repo/leap" && rustc --print sysroot)

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

dist=$work/dist
mkdir -p "$dist/bin/native" "$dist/toolchain" "$dist/elan/toolchains/$LEAN_ELAN" "$dist/src"
cp "$leap" "$dist/bin/leap-elab"
cp "$launch" "$dist/bin/leap-launch"
cp "$repo/release/commands.txt" "$dist/commands.txt"
while IFS= read -r cmd; do
  case $cmd in ''|'#'*) continue ;; esac
  ln -s leap-elab "$dist/bin/$cmd"
done < "$repo/release/commands.txt"
cp "$native_dir"/*.so "$dist/bin/native/"
for entry in "$toolchain"/*; do
  base=$(basename "$entry")
  if [ "$base" = "artifacts" ]; then
    ln -s "$entry" "$dist/toolchain/artifacts"
  elif [ -d "$entry" ] || [ -f "$entry" ]; then
    cp -a "$entry" "$dist/toolchain/$base"
  fi
done
rm -f "$dist/toolchain/.readers.lock" "$dist/toolchain/.update.lock"
ln -s "$sysroot" "$dist/sysroot"
ln -s "$stock/src/lean" "$dist/src/lean"

mkdir -p "$work/bundle-home"
HOME="$work/bundle-home" LEAP_TOOLCHAIN="$dist/toolchain" \
  "$dist/bin/leap-elab" bundle-programs "$dist/programs" > "$work/bundle.log" 2>&1 \
  || { cat "$work/bundle.log" >&2; echo "executable: bundle-programs failed" >&2; exit 1; }
rm -f "$dist/toolchain/.readers.lock" "$dist/toolchain/.update.lock"

LEAP_TOOLCHAIN="$dist/toolchain" "$dist/bin/leap-elab" cache-identity > "$work/identity.json"
revision=$(git -C "$repo" rev-parse HEAD)
python3 - "$dist/metadata.json" "$revision" "$platform" "$dist/toolchain" "$lean_toolchain" "$work/identity.json" "$patch" <<'PY'
import json, sys
from pathlib import Path
out, revision, platform, set_, toolchain, identity, patch = sys.argv[1:]
s = Path(set_)
Path(out).write_text(json.dumps({
    "revision": revision,
    "platform": platform,
    "toolchain": toolchain,
    "patches": [patch],
    "artifactFormat": (s / "format").read_text().strip(),
    "leapmetaKey": (s / "leapmeta-key").read_text().strip(),
    **json.loads(Path(identity).read_text()),
}, indent=1) + "\n")
PY

kit=$work/leap-kit.tar.zst
SOURCE_DATE_EPOCH=$(git -C "$repo" log -1 --format=%ct) \
  bash "$repo/release/executable-kit.sh" "$stock" "$dist" "$kit"
bash "$repo/release/test-executable.sh" "$dist" "$kit" "$patch"
echo "executable: ok"
