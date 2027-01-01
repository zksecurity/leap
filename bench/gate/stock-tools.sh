#!/usr/bin/env bash
# bench/gate/stock-tools.sh OUT: the tools beside the elaborator against stock Lean's: `lake check`, `leanchecker` and `lake setup-file` (leap/*-regress.sh),
# at once, with this checkout's build of leap and a copy of its toolchain set, as leap writes into the set. OUT gets a log of each. Exits 1 when one of
# their checks fails, each named with its log's end.
set -euo pipefail
out=$(realpath -m "$1")
repo=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$out"
work=$(mktemp -d "$HOME/stock-tools.XXXXXX")
trap 'find "$work" -type d ! -perm -u+w -exec chmod u+w {} +; rm -rf "$work"' EXIT
set=$(bash "$repo/bench/leap-toolchain.sh" "$repo")
cp -r --no-preserve=mode "$set" "$work/toolchain"
mkdir "$work/tmp"
export LEAP_TOOLCHAIN=$work/toolchain TMPDIR=$work/tmp
declare -A started
for tool in check leanchecker setup-file; do
  timeout -k 10 3600 bash "$repo/leap/$tool-regress.sh" "$repo/leap/target/release/leap-elab" > "$out/$tool.log" 2>&1 & started[$tool]=$!
done
failed=0
for tool in "${!started[@]}"; do
  ended=0
  wait "${started[$tool]}" || ended=$?
  [ "$ended" != 0 ] || continue
  failed=1
  echo "stock-tools: $tool failed (exit $ended):" >&2
  if grep -qa FAIL "$out/$tool.log"; then grep -a FAIL "$out/$tool.log" | cut -c1-600 >&2; else tail -n 20 "$out/$tool.log" >&2; fi
done
exit "$failed"
