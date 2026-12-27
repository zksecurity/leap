#!/usr/bin/env bash
# executable-tables.sh SET: whether release/executable-abi and release/executable-loaders are what a release's kits for native
# executables will want (release/executable-kit.sh compares them), by this checkout's leap-elab and the toolchain set SET, made over
# this checkout's own Lean core: another core differs from stock's in other places. Prints the differences, for each Lean patch of
# lean-patches.tsv, whose stock toolchain it installs when it is not there. Exits nonzero when there are any.
set -uo pipefail
set=$(cd "$1" && pwd) || exit 2
repo=$(cd "$(dirname "$0")/../.." && pwd)
new=$(mktemp -d) || exit 2
trap 'rm -rf -- "$new"' EXIT
status=0
while read -r patch _; do
  name=leanprover--lean4---v$patch
  stock=${ELAN_HOME:-$HOME/.elan}/toolchains/$name
  [ -x "$stock/bin/lean" ] || "${ELAN_HOME:-$HOME/.elan}/bin/elan" toolchain install "leanprover/lean4:v$patch" > "$new/elan.log" 2>&1 ||
    { echo "stock Lean $patch cannot be installed:"; tail -n 3 "$new/elan.log"; status=1; continue; }
  if ! LEAP_TOOLCHAIN=$set "$repo/leap/target/release/leap-elab" executable-abi "$patch" "$stock" "$new/loaders.tsv" > "$new/abi.tsv" 2> "$new/log"; then
    echo "executable-abi failed for Lean $patch:"
    tail -n 20 "$new/log"
    status=1
    continue
  fi
  for table in abi loaders; do
    diff -u --label "release/executable-$table/$name.tsv" --label "of this build" "$repo/release/executable-$table/$name.tsv" "$new/$table.tsv" || status=1
  done
done < <(awk '!/^[[:space:]]*(#|$)/' "$repo/leap/lean-meta/lean-patches.tsv")
exit $status
