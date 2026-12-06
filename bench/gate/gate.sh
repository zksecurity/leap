#!/usr/bin/env bash
# bench/gate/gate.sh SHA OUT: the CI, the correctness gate a landing passes (land runs it on its merge), on SHA's tree:
# its shards at once, each a remote-run on a gate VM of its own (pool role gate), into OUT/NAME with its log in
# OUT/NAME.log; then the verdict (verdict.py: nothing in the CI's scope fails), OUT/verdict.txt, the exit status 0 when it
# passes. It runs through the CI's merge queue (bench/gate/queue.sh, the host's main checkout's): waiting candidates are
# merged together and run as one CI in a gate slot (two), a failing batch halved down to the candidate that fails, so
# that OUT's verdict may be a batch's (verdict.txt names it).
# Each run is a line of $R/gates.jsonl (the dashboard's velocity data): when it was asked for, when it got its slot and
# when it ended, the revision, the verdict and its number of failures, the shards' VM time and cost, how many shards
# started cold (on a VM stopped while idle, which a resume of minutes brings back) and the causes the CI covers
# (causes.json). OUT/shards.txt has a line per shard: its name, exit status, seconds, and cold or warm.
#   mathlib-1..3  cold leap builds of select.py's Mathlib shards, each in its project's workspace with that project's
#                 representatives, compared with stock (shard-mathlib.sh)
#   core-tests    select.py's Lean core slice with IR, then its Lean tests (shard-core-tests.sh): OUT/core, OUT/tests
#   ignored       the elaborator's tests that need the meta layer's images or a snapshot (shard-ignored.sh): OUT/ignored
#   verus         the kernel's Verus gate (shard-verus.sh), when the candidate changes kernel/src/verified_*.rs or
#                 kernel/verification/: OUT/verus
set -euo pipefail
# The queue is the host main checkout's (bench/gate/queue.sh): this CI runs once it holds a gate slot.
[ -n "${GATE_SLOT:-}" ] || exec bash "$HOME/code/leap/bench/gate/queue.sh" "$(readlink -f "$0")" "$@"
sha=$(git -C "$HOME/code/leap" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
R=$HOME/code/leap-scratch/remote
echo "$sha" > "$out/revision"
asked=$GATE_ASKED started=$GATE_STARTED
tree=$(mktemp -d /tmp/gate.XXXXXX)
git -C "$HOME/code/leap" worktree add -q --detach "$tree" "$sha"
trap '(source "$tree/bench/remote/lib.sh" 2> /dev/null && shared_unpin) || true; git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
cd "$tree"
# One generation of the shared data for every shard, pinned for this process: the newest one the revision reads
# (shared_newest_for: a landing that changed the formats after the candidate merged main publishes a generation it
# cannot read), and the same for every shard (each remote-run would otherwise pin the newest when it leases).
export REMOTE_SHARED_GENERATION
REMOTE_SHARED_GENERATION=$(source bench/remote/lib.sh && REMOTE_SHARED_GENERATION=$(shared_newest_for "$sha") && shared_pin > /dev/null &&
  echo "$SHARED_PINNED")
shard() {
  local name=$1 t=$SECONDS status=0
  shift
  # On the gate VMs, whoever calls: land runs with its caller's own VM in REMOTE_VM, which remote-run would take.
  env -u REMOTE_VM REMOTE_TYPE=xlarge bench/remote/remote-run "$@" > "$out/$name.log" 2>&1 || status=$?
  echo "$name $status $((SECONDS - t)) $(grep -q '^remote: resuming .*, stopped while idle$' "$out/$name.log" && echo cold || echo warm)" >> "$out/shards.txt"
}
# start NAME CMD...: shard NAME in the background, listed in OUT/planned.txt first, so that the verdict fails a shard
# whose wrapper ended without its row in shards.txt.
start() {
  echo "$1" >> "$out/planned.txt"
  shard "$@" &
  pids+=($!)
}
: > "$out/shards.txt"
: > "$out/planned.txt"
pids=()
for k in 1 2 3; do
  start "mathlib-$k" bench/gate/shard-mathlib.sh "$out/mathlib-$k" "bench/gate/mathlib-$k.txt" "$(cat "bench/gate/workspace-$k.txt")"
done
start core-tests bench/gate/shard-core-tests.sh "$out"
start ignored bench/gate/shard-ignored.sh "$out"
# The kernel's Verus gate, for a candidate that changes its verified code or its proofs (against main, where it forked).
if git diff --name-only "$(git -C "$HOME/code/leap" merge-base origin/main "$sha")" "$sha" |
    grep -qE '^kernel/(src/verified_[^/]*\.rs|verification/)'; then
  start verus bench/gate/shard-verus.sh "$out"
fi
for pid in "${pids[@]}"; do wait "$pid" || true; done
status=0
python3 -B bench/gate/verdict.py "$out" || status=$?
ended=$(date +%s)
seconds=$(awk '{s += $3} END {print s + 0}' "$out/shards.txt")
jq -nc --argjson asked "$asked" --argjson started "$started" --argjson ended "$ended" --arg revision "$sha" \
  --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" --argjson failures "$(jq '.failures | length' "$out/verdict.json")" \
  --argjson vmSeconds "$seconds" --argjson cold "$(grep -c ' cold$' "$out/shards.txt")" --argjson covered "$(jq .covered bench/gate/causes.json)" --argjson causes "$(jq .causes bench/gate/causes.json)" \
  '{asked: $asked, started: $started, ended: $ended, revision: $revision, pass: $pass, failures: $failures,
    vmSeconds: $vmSeconds, dollars: ($vmSeconds / 3600 * 0.20), cold: $cold, covered: $covered, causes: $causes}' >> "$R/gates.jsonl"
cat "$out/verdict.txt"
exit "$status"
