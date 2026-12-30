#!/usr/bin/env bash
# Every file of regressions/ checked by `leap lean`, outside any workspace and with a fresh cache: stock Lean accepts each
# (validation runs both, bench/validate-part.sh's leap-build part), and leap must. Those of `refused` it is known to
# refuse: their fix takes them out of the list.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
refused=" SameHead.lean SameHeadBody.lean SameHeadStuck.lean "  # (kernel) deterministic timeout
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$(realpath "${LEAP:-$repo/leap/target/release/leap-elab}")
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} LEAN_TOOLCHAIN LEAP_TOOLCHAIN=$scratch/deps/leap/$name
mkdir "$work/home"
export HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
ln -s "$leap" "$work/leap"
cd "$work"
failed=0
for src in "$here"/regressions/*.lean; do
  file=${src##*/}
  [[ $refused != *" $file "* ]] || continue
  cp "$src" .
  status=0
  rm -f report
  python3 -B "$here/limited.py" 120 report ./leap lean "$file" > log 2>&1 || status=$?
  [ "$status" = 0 ] || { echo "leap lean $file exited $status"; tail -40 log; failed=1; }
  # It took too long. Whether that is the file's doing, or the machine's at that moment, a second run tells.
  [ ! -e report ] || {
    timeout 20 c++filt < report || cat report
    status=0 begun=$SECONDS
    timeout -k 5 120 ./leap lean "$file" > log 2>&1 || status=$?
    echo "leap lean $file, once more: exited $status after $((SECONDS - begun)) s"
  }
done
[ "$failed" = 0 ] || exit 1
echo "leap-build regressions: pass"
