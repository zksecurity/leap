#!/usr/bin/env bash
# release/aarch64/user.sh TAG CACHES OUT: a user's first build with the release TAG of the site install.sh reads, installed into
# the caller's HOME: a project that imports Mathlib, whose dependencies `leap cache get` takes from the release server as it
# will be once the archives under CACHES are published (serve.py), then `leap build`; their logs into OUT. Fails when an
# archive is not taken or not whole, so that the build makes a module of the dependencies or refuses the snapshot. Runs
# packages' code: as unprivileged.sh runs it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tag=$1 caches=$(realpath "$2") out=$(realpath -m "$3")
sh "$here/../../install.sh" "$tag"
leap=$HOME/.leap/bin/leap
lean=$(awk -v t="$tag" '$1 == t {print $2}' "$here/../tags.txt" | sort -V | tail -n 1)
work=$(mktemp -d)
# leap goes on completing the archives' deferred parts after a build (`leap cache complete`), in the project too.
trap 'kill "${server:-}" 2> /dev/null || true; rm -rf -- "$work" 2> /dev/null || true' EXIT
mkdir -p "$out" "$work/project"
python3 -B "$here/serve.py" "$caches" "https://leap.mitscha-baude.at/cache/$lean" 0 "$lean" > "$work/port" & server=$!
until [ -s "$work/port" ]; do kill -0 "$server"; sleep 0.2; done
export LEAP_CACHE_URL=http://127.0.0.1:$(cat "$work/port")

cd "$work/project"
echo "leanprover/lean4:v$lean" > lean-toolchain
printf 'name = "first"\ndefaultTargets = ["First"]\n\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4"\nrev = "v%s"\n\n[[lean_lib]]\nname = "First"\n' "$lean" > lakefile.toml
printf 'import Mathlib\n\nexample (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n' > First.lean
MATHLIB_NO_CACHE_ON_UPDATE=1 "$HOME/.leap/front/bin/lake" update > "$out/update.log" 2>&1 || { cat "$out/update.log"; exit 1; }
time "$leap" cache get 2>&1 | tee "$out/get.log"
packages=$(python3 -c 'import json; print(len(json.load(open("lake-manifest.json"))["packages"]))')
taken=$(grep -cE '^downloaded [^ ]+ \([0-9]+ modules' "$out/get.log" || true)
[ "$taken" = "$packages" ] || { echo "release/aarch64/user.sh: took $taken archives, not those of the $packages packages" >&2; exit 1; }
time "$leap" build 2>&1 | tee "$out/build.log"
if grep -h '^warning: the leap cache' "$out/get.log" "$out/build.log" || grep '^Building dependency set' "$out/build.log"; then
  echo "release/aarch64/user.sh: the archives are not whole" >&2
  exit 1
fi
grep -q "^downloaded what a build derived from mathlib's dependency set" "$out/get.log" "$out/build.log" ||
  { echo "release/aarch64/user.sh: the snapshot of Mathlib's set was not taken" >&2; exit 1; }
echo "release/aarch64/user.sh: $taken archives and the snapshot of their set taken, none of their modules built"
