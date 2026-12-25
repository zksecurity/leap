#!/usr/bin/env bash
# lane-run bench/gate/shard-core-tests.sh OUT: the CI's Lean core and Lean test parts, on one gate VM in the
# candidate's checkout, one after the other.
# OUT/core: every module of Init and Std from source over none (dependencies.py core, which compares each module's
#   declarations, records and IR with stock's), then every module of Lean and Lake over that set (dependencies.py lean),
#   into OUT/core/{core,lean} (summary.json, status.jsonl).
# OUT/tests: every Lean test stock passes (bench/lean-tests/run.py build, its two shards at once), into
#   OUT/tests/ours-K.jsonl; then, when at most ten failed, each of them once more, alone on the machine, into
#   OUT/tests/again/N/ours-0.jsonl (verdict.py: a test that passes then is unsteady, not failed). None starts later than
#   ten minutes after the first.
# The unit tests (unit-tests.sh) are a shard of their own, on a VM of their own; the checks of stock .olean reuse, the
# checkpoints and the language server another's (shard-checks.sh).
# OUT/timing-core-tests.txt: each part's wall seconds.
set -uo pipefail
out=$1
status=0
work=$(mktemp -d /tmp/gate-core-tests.XXXXXX) || exit 1
trap 'rm -rf "$work"' EXIT
# timed NAME CMD...: CMD, and its wall seconds a line of OUT/timing-core-tests.txt ("NAME SECONDS").
timed() {
  local name=$1 t=$SECONDS s=0
  shift
  "$@" || s=$?
  echo "$name $((SECONDS - t))" >> "$out/timing-core-tests.txt"
  return "$s"
}
# modules ROOTS: Lean core's modules under ROOTS (alternatives of a regular expression).
modules() { cut -d' ' -f1 "$HOME/code/leap-scratch/deps/ours/modules.txt" | grep -E "^($1)(\.|$)"; }
part() {
  local name=$1 w=$work/$1
  shift
  rm -rf "$out/core/$name"
  mkdir -p "$out/core/$name"
  python3 -B bench/file-build/dependencies.py "$w" "$@" > "$out/core/$name/log" 2>&1 || status=1
  for f in summary.json build/status.jsonl; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/core/$name/"; done
}
# The Init and Std set stays on the VM ($work/core/set): copying it back would cost the CI minutes.
# Lean tests read the published deps/lean (independent of that set), so they run alongside core -> lean:
# 8 lanes for core/lean + 2x4 lanes for tests saturate a 16-vCPU xlarge gate VM without memory pressure (~5-6 GiB peak).
rm -rf "$out/timing-core-tests.txt" "$out/tests/again"
cpus=$(nproc 2>/dev/null || echo 8)
test_lanes=$(( cpus >= 16 ? 4 : cpus >= 8 ? 2 : 1 ))
mkdir -p "$out/tests"
pids=()
(
  timed core part core core $(modules 'Init|Std')
  if [ -s "$work/core/set/modules.txt" ]; then
    timed lean part lean lean --deps "$work/core/set" $(modules 'Lean|Lake')
  fi
  exit "$status"
) &
pids+=($!)
for k in 0 1; do
  LEAP_BUILD_LANES=$test_lanes timed "tests-$k" python3 -B bench/lean-tests/run.py build "$out/tests" "$k/2" > "$out/tests/shard-$k.log" 2>&1 &
  pids+=($!)
done
for p in "${pids[@]}"; do wait "$p" || status=1; done
rm -rf "$work/core" "$work/lean"
mapfile -t failed < <(python3 -B bench/lean-tests/run.py failed "$out/tests")
# again TEST...: a run of its own for each, as the tests of one run share the machine.
again() {
  local i begun=$SECONDS
  for i in $(seq $#); do
    [ $((SECONDS - begun)) -lt 600 ] || break
    python3 -B bench/lean-tests/run.py build "$out/tests/again/$i" 0/1 "${!i}" || return
  done
}
if [ "${#failed[@]}" -gt 0 ] && [ "${#failed[@]}" -le 10 ]; then
  timed tests-again again "${failed[@]}" > "$out/tests/again.log" 2>&1 || status=1
fi
exit "$status"
