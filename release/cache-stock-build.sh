#!/usr/bin/env bash
# release/cache-stock-build.sh DIR NAME: stock Lean's build of every module of the package NAME in the workspace DIR, beside leap's build in
# the user's cache, with an elan and a stock toolchain of its own (bench/ci/elan.sh) in a HOME of its own. `leap cache pack` compares the two
# and records stock's builds in NAME's archive, by which a user's leap tells whether a package that stock Lean built over NAME (its release
# build) fits over leap's build of NAME. Mathlib's builds are the ones its own cache publishes.
set -euo pipefail
dir=$1 name=$2
here=$(cd "$(dirname "$0")" && pwd)
HOME=$(mktemp -d)
trap 'rm -rf -- "$HOME"' EXIT
export HOME ELAN_HOME=$HOME/.elan
bash "$here/../bench/ci/elan.sh"
lake=$ELAN_HOME/bin/lake
cd "$dir"
if [ "$name" = mathlib ]; then "$lake" exe cache get; fi
"$lake" build "@$name"
