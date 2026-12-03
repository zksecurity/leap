#!/usr/bin/env bash
# remote-run bench/gate/shard-core-tests.sh OUT: the CI's Lean core and Lean test parts, on one gate VM in the
# candidate's checkout, one after the other.
# OUT/core: select.py's core slice: core-roots.txt's Init and Std modules from source over none (dependencies.py core,
#   which compares each module's declarations, records and IR with stock's), then lean-roots.txt's Lean and Lake modules
#   over that set (dependencies.py lean), into OUT/core/{core,lean} (summary.json, status.jsonl).
# OUT/tests: select.py's tests (tests.txt), each a build of its own (bench/lean-tests/run.py build, its two shards at
#   once), into OUT/tests/ours-K.jsonl.
# OUT/lsp: one language-server session on the candidate, open, edit and close (bench/lsp/session.py).
# OUT/stock-olean: the cases of stock .olean reuse (bench/gate/stock-olean.sh), beside the tests, into
#   OUT/stock-olean/results.jsonl.
# OUT/checkpoints: the elaborator's checkpoints test binary (bench/gate/checkpoints.sh), run to completion after the
#   tests so the CI catches crashes (SIGSEGV/SIGABRT/OOM), into OUT/checkpoints/result.json.
set -uo pipefail
out=$1
here=bench/gate
status=0
part() {
  local name=$1 w=/tmp/gate-$1
  shift
  rm -rf "$w" "$out/core/$name"
  mkdir -p "$out/core/$name"
  python3 -B bench/file-build/dependencies.py "$w" "$@" > "$out/core/$name/log" 2>&1 || status=1
  for f in summary.json build/status.jsonl; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/core/$name/"; done
}
# The Init and Std set stays on the VM (/tmp/gate-core/set): copying it back would cost the CI minutes.
part core core $(cat "$here/core-roots.txt")
if [ -s /tmp/gate-core/set/modules.txt ]; then
  part lean lean --deps /tmp/gate-core/set $(cat "$here/lean-roots.txt")
fi
mkdir -p "$out/tests"
pids=()
for k in 0 1; do
  python3 -B bench/lean-tests/run.py build "$out/tests" "$k/2" $(cat "$here/tests.txt") > "$out/tests/shard-$k.log" 2>&1 &
  pids+=($!)
done
bash bench/gate/stock-olean.sh "$out/stock-olean" > "$out/stock-olean.log" 2>&1 &
pids+=($!)
for p in "${pids[@]}"; do wait "$p" || status=1; done
bash bench/gate/checkpoints.sh "$out/checkpoints" > "$out/checkpoints.log" 2>&1 || status=1
# One language-server session, open, edit and close (bench/lsp/session.py), on the native library checkpoints.sh built and
# this revision's artifact toolchain set: OUT/lsp/lsp.json.
LEAP_TOOLCHAIN=$HOME/code/leap-scratch/deps/leap/$(python3 -B bench/remote/leapmeta-key.py dir HEAD) \
  python3 -B bench/lsp/session.py "$out/lsp" > "$out/lsp.log" 2>&1 || status=1
rm -rf /tmp/gate-core /tmp/gate-lean
exit "$status"
