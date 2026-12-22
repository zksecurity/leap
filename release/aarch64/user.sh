#!/usr/bin/env bash
# release/aarch64/user.sh SITE TAG CACHES: a user's first build with the release TAG of the release site SITE
# (site.sh's): installed by the checkout's install.sh into the caller's HOME, then a project that imports Mathlib, whose
# dependencies `leap cache get` takes from a server of the archives under CACHES (CACHES/cache-NAME, each package's cache
# script's output), then `leap build`. Fails when an archive is not taken, or when the build compiles more of the
# dependencies than the modules the archives leave out as path-dependent (at most ten a package, cache-package.sh).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
site=$(realpath "$1") tag=$2 caches=$(realpath "$3")
lean=$(awk -v t="$tag" '$1 == t {print $2}' "$site/release/tags.txt")
work=$(mktemp -d)
trap 'kill "${server:-}" 2> /dev/null || true; rm -rf -- "$work"' EXIT
export LEAP_RELEASE_URL=file://$site LEAP_DOWNLOAD_URL=file://$site/download
sh "$here/../../install.sh" "$tag"
leap=$HOME/.leap/bin/leap

# The server's directory of the Lean version: every archive's manifest and packs together.
mkdir "$work/cache" "$work/project"
for archive in "$caches"/cache-*/"$lean"; do cp -rn "$archive/." "$work/cache/"; done
python3 -m http.server 8765 --bind 127.0.0.1 --directory "$work/cache" > "$work/server.log" 2>&1 & server=$!
export LEAP_CACHE_URL=http://127.0.0.1:8765
for _ in $(seq 50); do curl -s -o /dev/null "$LEAP_CACHE_URL/" && break; sleep 0.2; done

cd "$work/project"
echo "leanprover/lean4:v$lean" > lean-toolchain
printf 'name = "first"\ndefaultTargets = ["First"]\n\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4"\nrev = "v%s"\n\n[[lean_lib]]\nname = "First"\n' "$lean" > lakefile.toml
printf 'import Mathlib\n\nexample (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n' > First.lean
MATHLIB_NO_CACHE_ON_UPDATE=1 "$HOME/.leap/front/bin/lake" update
time "$leap" cache get 2>&1 | tee "$work/get.log"
packages=$(python3 -c 'import json; print(len(json.load(open("lake-manifest.json"))["packages"]))')
taken=$(grep -cE '^downloaded [^ ]+ \([0-9]+ modules' "$work/get.log" || true)
[ "$taken" = "$packages" ] || { echo "release/aarch64/user.sh: took $taken archives, not those of the $packages packages" >&2; exit 1; }
time "$leap" build 2>&1 | tee "$work/build.log"
built=$(grep -cE '^. \[[0-9]+/[0-9]+\] Built ' "$work/build.log" || true)
[ "$built" -le $((10 * packages + 2)) ] || { echo "release/aarch64/user.sh: the build compiled $built modules over the archives" >&2; exit 1; }
echo "release/aarch64/user.sh: $taken archives taken, $built modules built"
