#!/usr/bin/env bash
# release/stock-build.sh DIR NAME: stock Lean's build of every module of the package NAME in the workspace DIR, beside leap's build in
# the user's cache, with the elan of $ELAN_HOME. `leap cache pack` compares the two and records stock's builds in NAME's archive, by
# which a user's leap tells whether a package that stock Lean built over NAME (its release build) fits over leap's build of NAME.
# Mathlib's builds are the ones its own cache publishes. leap's caches and settings stay out of it.
set -euo pipefail
dir=$1 name=$2
lake=$ELAN_HOME/bin/lake
cd "$dir"
if [ "$name" = mathlib ]; then "$lake" exe cache get; fi
"$lake" build "@$name"
