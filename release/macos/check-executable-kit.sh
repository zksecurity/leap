#!/usr/bin/env bash
# release/macos/check-executable-kit.sh [--kit-sources DIR] LEAP_ELAB [REPO]: builds and tests the macOS arm64
# executable kit(s) of REPO (default: this script's checkout) (release/executable-kit.sh, release/kit_sources.py, and
# release/test-executable.sh) without building Lean core and LeapMeta from source, by borrowing `toolchain/` from the
# latest published macOS release of the same Lean version when its artifactFormat, leapmetaKey, and toolchain match
# REPO. When no published release matches (for example on a format or LeapMeta change), validates release/kit-sources
# tables statically and prints an explicit notice before skipping the borrowed-toolchain build so the skip is never
# silent. --kit-sources DIR overrides the directory holding kit_sources.py and kit-sources/ (default: REPO/release).
set -euo pipefail
os=$(uname -s)
arch=$(uname -m)
if [ "$os-$arch" != "Darwin-arm64" ]; then
  echo "release/macos/check-executable-kit.sh: macOS arm64 only (got $os-$arch)" >&2
  exit 1
fi
real_path() { python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$1"; }
notice() {
  echo "release/macos/check-executable-kit.sh: $*"
  if [ "${GITHUB_ACTIONS:-}" = true ]; then
    echo "::notice::$*"
  fi
}

kit_sources_dir=
if [ "${1:-}" = "--kit-sources" ]; then
  kit_sources_dir=$(real_path "$2")
  shift 2
fi
repo=$(real_path "${2:-$(dirname "$0")/../..}")
kit_sources_dir=${kit_sources_dir:-$repo/release}
elab=$(real_path "$1")
bindir=$(dirname "$elab")
launch=$bindir/leap-launch
unpack=$bindir/leap-unpack
[ -x "$elab" ] || { echo "release/macos/check-executable-kit.sh: missing executable $elab" >&2; exit 1; }
[ -x "$launch" ] || { echo "release/macos/check-executable-kit.sh: missing leap-launch beside $elab" >&2; exit 1; }
[ -x "$unpack" ] || { echo "release/macos/check-executable-kit.sh: missing leap-unpack beside $elab" >&2; exit 1; }

lean_toolchain=$(cat "$repo/leap/lean-meta/lean-toolchain")
base_lean=${lean_toolchain#leanprover/lean4:v}
lean_patches=()
while IFS= read -r patch; do
  [ -n "$patch" ] && lean_patches+=("$patch")
done < <(awk '!/^[[:space:]]*(#|$)/ {print $1}' "$repo/leap/lean-meta/lean-patches.tsv")
[ "${#lean_patches[@]}" -gt 0 ] || { echo "release/macos/check-executable-kit.sh: no patches in leap/lean-meta/lean-patches.tsv" >&2; exit 1; }

# Always validate kit-sources tables for all listed patches, even if a format/LeapMeta change skips the kit build.
python3 -B - "$kit_sources_dir" "${lean_patches[@]}" <<'PY'
import sys
sys.path.insert(0, sys.argv[1])
import kit_sources
patches = sys.argv[2:]
rows = kit_sources.rows("darwin-aarch64", patches)
print(f"kit_sources.rows(darwin-aarch64, {patches}): {len(rows)} sources ok")
PY

want_format=$("$elab" artifact-format)
want_leapmeta=$(cd "$repo" && python3 -B bench/leapmeta-key.py rev HEAD)

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

release_url=${LEAP_RELEASE_URL:-https://leap.mitscha-baude.at}
download_url=${LEAP_DOWNLOAD_URL:-https://github.com/zksecurity/leap/releases/download}

versions_file=$work/versions.txt
if ! curl -fsSL --retry 3 --retry-all-errors "$release_url/versions.txt" -o "$versions_file"; then
  cp "$repo/release/versions.txt" "$versions_file"
fi
tag=$(awk -v l="$base_lean" '!/^[[:space:]]*(#|$)/ && $1 == l {print $2; exit}' "$versions_file")
if [ -z "$tag" ]; then
  notice "Skipping macOS executable-kit build/test: no published release for Lean $base_lean in versions.txt (release-macos.yml tests it from source)."
  exit 0
fi

meta_file=$work/metadata-darwin-aarch64.json
meta_http=$(curl -sSL --retry 3 --retry-all-errors -o "$meta_file" -w '%{http_code}' "$download_url/$tag/metadata-darwin-aarch64.json" || true)
if [ "$meta_http" = "404" ]; then
  notice "Skipping macOS executable-kit build/test: published release $tag has no darwin-aarch64 metadata (release-macos.yml tests it from source)."
  exit 0
fi
if [ "$meta_http" != "200" ]; then
  echo "release/macos/check-executable-kit.sh: failed to fetch $download_url/$tag/metadata-darwin-aarch64.json (HTTP $meta_http)" >&2
  exit 1
fi

mismatch=$(python3 - "$meta_file" "$lean_toolchain" "$want_format" "$want_leapmeta" <<'PY'
import json, sys
meta = json.load(open(sys.argv[1]))
want = {"toolchain": sys.argv[2], "artifactFormat": sys.argv[3], "leapmetaKey": sys.argv[4]}
diffs = [f"{k} (published={meta.get(k)!r}, checkout={v!r})" for k, v in want.items() if meta.get(k) != v]
print("; ".join(diffs))
PY
)
if [ -n "$mismatch" ]; then
  notice "Skipping macOS executable-kit build/test: published release $tag does not match this checkout: $mismatch (expected on format or LeapMeta changes; release-macos.yml tests it from source)."
  exit 0
fi

echo "release/macos/check-executable-kit.sh: borrowing toolchain/ from published macOS release $tag"
sums_file=$work/SHA256SUMS
curl -fsSL --retry 3 --retry-all-errors "$download_url/$tag/SHA256SUMS" -o "$sums_file"
archive_name="leap-$tag-darwin-aarch64.tar.zst"
if ! awk -v f="$archive_name" '$2 == f || $2 == ("*" f) {found=1} END {exit !found}' "$sums_file"; then
  archive_name="leap-$tag-darwin-aarch64.tar.gz"
fi
expected_sha=$(awk -v f="$archive_name" '$2 == f || $2 == ("*" f) {count++; h=$1} END {if (count == 1) print h}' "$sums_file")
[ -n "$expected_sha" ] || { echo "release/macos/check-executable-kit.sh: $archive_name missing or duplicated in $tag SHA256SUMS" >&2; exit 1; }

archive_path=$work/$archive_name
curl -fsSL --retry 3 --retry-all-errors "$download_url/$tag/$archive_name" -o "$archive_path"
actual_sha=$(shasum -a 256 "$archive_path" | awk '{print $1}')
[ "$actual_sha" = "$expected_sha" ] || {
  echo "release/macos/check-executable-kit.sh: SHA-256 mismatch for $archive_name (got $actual_sha, expected $expected_sha)" >&2
  exit 1
}

mkdir -p "$work/published"
if [[ $archive_name == *.tar.zst ]]; then
  command -v zstd > /dev/null || { echo "release/macos/check-executable-kit.sh: zstd is required" >&2; exit 1; }
  zstd -dc "$archive_path" | tar -C "$work/published" -xf - "leap-$tag-darwin-aarch64/toolchain"
else
  tar -C "$work/published" -xzf "$archive_path" "leap-$tag-darwin-aarch64/toolchain"
fi
toolchain_src=$work/published/leap-$tag-darwin-aarch64/toolchain
[ -f "$toolchain_src/modules.txt" ] || { echo "release/macos/check-executable-kit.sh: extracted release lacks toolchain/modules.txt" >&2; exit 1; }

export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
export RUSTUP_TOOLCHAIN=$(cd "$repo/leap" && rustup show active-toolchain | cut -d' ' -f1)
unset LEAP_BUILD_CACHE LEAP_RUN_CACHE_DIR LEAP_LEAN_PATH LEAN_PATH

for patch in "${lean_patches[@]}"; do
  "$ELAN_HOME/bin/elan" toolchain install "leanprover/lean4:v$patch"
done

base_stock=$(cd "$ELAN_HOME/toolchains/leanprover--lean4---v$base_lean" && pwd -P)
sysroot=$(cd "$repo/leap" && rustc --print sysroot)

dist=$work/dist
mkdir -p "$dist/bin" "$dist/src"
cp "$elab" "$dist/bin/leap-elab"
cp "$launch" "$dist/bin/leap-launch"
cp "$unpack" "$dist/bin/leap-unpack"
for cmd in leap lean lake; do
  ln -s leap-elab "$dist/bin/$cmd"
done
cp "$base_stock/bin/leantar" "$dist/bin/leantar"
mv "$toolchain_src" "$dist/toolchain"
rm -f "$dist/toolchain/.readers.lock" "$dist/toolchain/.update.lock"
for patch in "${lean_patches[@]}"; do
  mkdir -p "$dist/elan/toolchains/leanprover--lean4---v$patch"
done
ln -s "$sysroot" "$dist/sysroot"
ln -s "$base_stock/src/lean" "$dist/src/lean"

# Skip rebuilding the 2,205-module native library for the borrowed toolchain; the kit and executable tests
# only compile tiny fixtures and exercise the executable-kit / clang / link / ABI / loader paths.
export LEAP_NATIVE=off

mkdir -p "$work/bundle-home"
HOME="$work/bundle-home" LEAP_TOOLCHAIN="$dist/toolchain" \
  "$dist/bin/leap-elab" bundle-programs "$dist/programs" > "$work/bundle.log" 2>&1 \
  || { cat "$work/bundle.log" >&2; echo "release/macos/check-executable-kit.sh: bundle-programs failed" >&2; exit 1; }
rm -f "$dist/toolchain/.readers.lock" "$dist/toolchain/.update.lock"

LEAP_TOOLCHAIN="$dist/toolchain" "$dist/bin/leap-elab" cache-identity > "$work/identity.json"
revision=$(git -C "$repo" rev-parse HEAD)
python3 - "$dist/metadata.json" "$revision" "darwin-aarch64" "$dist/toolchain" "$lean_toolchain" "$work/identity.json" "${lean_patches[@]}" <<'PY'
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
PY

epoch=$(git -C "$repo" log -1 --format=%ct)
kits=()
for patch in "${lean_patches[@]}"; do
  kit=$work/leap-kit-$patch.tar.zst
  kits+=("$kit")
  stock=$(cd "$ELAN_HOME/toolchains/leanprover--lean4---v$patch" && pwd -P)
  SOURCE_DATE_EPOCH="$epoch" bash "$repo/release/executable-kit.sh" "$stock" "$dist" "$kit"
  python3 -B - "$kit_sources_dir" "$kit" "$patch" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
import kit_sources
bad = kit_sources.wrong(Path(sys.argv[2]), "darwin-aarch64", sys.argv[3])
if bad:
    sys.exit(f"release/macos/check-executable-kit.sh: kit_sources.wrong(darwin-aarch64, {sys.argv[3]}) rejected: {bad}")
print(f"kit_sources.wrong(darwin-aarch64, {sys.argv[3]}): ok")
PY
done
for i in "${!kits[@]}"; do
  bash "$repo/release/test-executable.sh" "$dist" "${kits[i]}" "${lean_patches[i]}"
done
echo "release/macos/check-executable-kit.sh: ok (${lean_patches[*]})"
