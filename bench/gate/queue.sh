#!/usr/bin/env bash
# bench/gate/queue.sh GATE SHA OUT: the CI's merge queue, which a candidate's bench/gate/gate.sh runs through the host's
# main checkout (~/code/leap), so that a change of it applies to every waiting CI at once. Each CI waiting for a gate
# slot ($R/gate-slot.K, two) holds a ticket in $R/gate-queue (its name the asking time; it names SHA and OUT). When a slot
# is free, the CI whose ticket is the oldest of a live process's leads a batch: it takes every waiting ticket, merges their
# candidates one after another onto origin/main (a candidate that conflicts with those before it is left out, with a
# verdict saying so) and runs one CI on that merge, with the batch's own bench/gate/gate.sh (the merged gate). When it
# passes, each candidate passes; when it fails, the batch is halved and each half run again, down to single candidates,
# so that a failing candidate gets its own verdict and the others pass. A batch of one runs the CI on its candidate as is.
# Each candidate's OUT then holds the verdict of the run that decided it (verdict.txt names the batch) and its exit status
# is that run's: land reads it as from a CI of its own. Its progress goes to standard error (land's log): its place in the
# queue while it waits, the batch it rides, and each of the batch's runs as it starts and ends (the leader writes them to
# the batch's progress.log, which riders follow). The first slot takes any batch; the second takes one of two
# candidates or more, or one whose candidate has waited SECOND_SLOT_WAIT seconds: a CI's VM time is the same whatever its
# batch's size, so a lone candidate waits a little for the first slot or for company rather than running alone at the
# full cost while the other CI runs. Batches are lines of $R/batches.jsonl: the candidates, the runs
# (their candidates, merge, pass) and when.
set -euo pipefail
gate=$1 sha=$2 out=$(realpath -m "$3")
R=$HOME/code/leap-scratch/remote
repo=$HOME/code/leap
Q=$R/gate-queue
SECOND_SLOT_WAIT=1800
# Until $R/ci-wait-long-until (Unix seconds, written by the infra agent for a day's spend), the second slot waits an hour.
[ "$(date +%s)" -ge "$(cat "$R/ci-wait-long-until" 2>/dev/null || echo 0)" ] || SECOND_SLOT_WAIT=3600
mkdir -p "$Q" "$out"
ticket=$Q/$(date +%s%N).$$
printf '%s %s %s\n' "$sha" "$out" "$(date +%s)" > "$ticket"
trap 'rm -f "$ticket" "$ticket".*' EXIT
# The oldest ticket of a live process (a dead one's is dropped), and the live tickets no batch has taken.
live() {
  local t pid
  for t in $(ls "$Q" | grep -E '^[0-9]+\.[0-9]+$' | sort -n); do
    pid=${t##*.}
    if kill -0 "$pid" 2> /dev/null; then echo "$Q/$t"; else rm -f "$Q/$t" "$Q/$t".*; fi
  done
}
# A rider's wait: done when the leader wrote its status; a leader that died takes its batch with it, so the rider
# waits for a slot again.
taken() {
  [ -e "$ticket.batch" ] || return 1
  local leader
  leader=$(cut -d' ' -f2 "$ticket.batch")
  kill -0 "$leader" 2> /dev/null && return 0
  rm -f "$ticket.batch"
  return 1
}
# The queue's lock ($Q/lock) makes choosing the leader, taking its slot and claiming its riders one step: without it a
# second ticket could see itself first while the leader claims, lead a batch of its own and claim the same riders.
exec {qlock}>> "$Q/lock"
said= shown=0
while :; do
  if [ -e "$ticket.batch" ]; then
    rider_dir=$HOME/code/leap-scratch/gates/batch-$(cut -d' ' -f1 "$ticket.batch")
    [ "$said" = "batch" ] || { echo "ci: in batch $(cut -d' ' -f1 "$ticket.batch") (its runs in $rider_dir)" >&2; said=batch; }
    if [ -f "$rider_dir/progress.log" ]; then
      tail -n +$((shown + 1)) "$rider_dir/progress.log" >&2
      shown=$(wc -l < "$rider_dir/progress.log")
    fi
  else
    ahead=$(live | while read -r t; do [ "$t" = "$ticket" ] && break; [ -e "$t.batch" ] || echo "$t"; done | wc -l)
    [ "$said" = "wait $ahead" ] || { echo "ci: waiting for a gate slot, $ahead candidates ahead" >&2; said="wait $ahead"; }
  fi
  if [ -e "$ticket.status" ]; then
    cat "$out/verdict.txt" 2> /dev/null || true
    exit "$(cat "$ticket.status")"
  fi
  flock "$qlock"
  if ! taken && [ "$(live | while read -r t; do [ -e "$t.batch" ] || { echo "$t"; break; }; done)" = "$ticket" ]; then
    slot=
    waiting=$(live | while read -r t; do [ -e "$t.batch" ] || echo "$t"; done | wc -l)
    asked_ns=${ticket##*/}
    waited=$(( $(date +%s) - ${asked_ns%%.*} / 1000000000 ))
    for k in 0 1; do
      [ "$k" = 0 ] || [ "$waiting" -ge 2 ] || [ "$waited" -ge "$SECOND_SLOT_WAIT" ] || continue
      exec {fd}>> "$R/gate-slot.$k"
      if flock -n "$fd"; then slot=$k; break; fi
      exec {fd}>&-
    done
    # The leader keeps the queue's lock until it has claimed its riders.
    [ -z "$slot" ] || break
  fi
  flock -u "$qlock"
  sleep 10
done
# The leader: every waiting ticket rides this batch, its own first.
batch=$(date -u +%m%d-%H%M%S)-$$
# Each rider's SHA, OUT and asking time, read once: a rider whose process ends meanwhile (its land cancelled) takes its
# ticket with it.
riders=()
declare -A SHA OUT ASKED
while read -r t; do
  [ -e "$t.batch" ] && continue
  read -r SHA[$t] OUT[$t] ASKED[$t] < "$t" || continue
  echo "$batch $$" > "$t.batch"
  riders+=("$t")
done < <(live)
flock -u "$qlock"
exec {qlock}>&-
started=$(date +%s)
asked=$(for t in "${riders[@]}"; do echo "${ASKED[$t]}"; done | sort -n | head -1)
bdir=$HOME/code/leap-scratch/gates/batch-$batch
mkdir -p "$bdir"
# progress MESSAGE: a line of the batch's progress, to this CI's log and the batch's progress.log for its riders.
progress() { echo "ci: $*" | tee -a "$bdir/progress.log" >&2; }
progress "batch $batch leads ${#riders[@]} candidates in gate slot $slot: its runs in $bdir"
tree=$(mktemp -d /tmp/batch.XXXXXX)
git -C "$repo" fetch -q origin
# The batch's base, resolved once: origin/main moves under other fetches of this repository meanwhile.
base=$(git -C "$repo" rev-parse --verify origin/main^{commit})
git -C "$repo" worktree add -q --detach "$tree" "$base"
runs=$(mktemp)
trap 'git -C "$repo" worktree remove --force "$tree"; rm -f "$ticket" "$ticket".* "$runs"' EXIT
# finish T STATUS DIR: rider T's verdict is DIR's (or, without DIR, its own OUT's already) and its status STATUS; the
# leader's own is its exit status (own).
# A passing rider's OUT/apart.txt lists the candidates it failed a run together with (APART): land stops before pushing
# onto a main that has one of them, the combination that failed.
own=1
declare -A APART
finish() {
  local t=$1 status=$2 dir=${3:-} rout=${OUT[$1]}
  [ -z "$dir" ] || { [ "$dir" = "$rout" ] || cp -a "$dir/." "$rout/"; }
  rm -f "$rout/apart.txt"
  [ "$status" != 0 ] || [ -z "${APART[$t]:-}" ] || printf '%s\n' ${APART[$t]} > "$rout/apart.txt"
  [ "$t" != "$ticket" ] || own=$status
  # A rider that ended meanwhile reads no status.
  [ -e "$t" ] || return 0
  echo "$status" > "$t.status.tmp" && mv "$t.status.tmp" "$t.status"
}
# run T...: the CI on the candidates T, merged onto the batch's base in order (one candidate: its own SHA), into its
# own directory; prints the directory, returns the CI's status. A merge that fails, or a head without every candidate
# in it, fails the run without a CI (it runs as a condition, where set -e does not apply: each step is checked).
run() {
  local head dir n=$# status=0 t
  dir=$bdir/run-$(($(wc -l < "$runs") + 1))
  mkdir -p "$dir"
  if [ "$n" = 1 ]; then
    head=${SHA[$1]}
  else
    head=
    git -C "$tree" merge --abort > /dev/null 2>&1 || true
    if git -C "$tree" checkout -q -f --detach "$base"; then
      head=$base
      for t in "$@"; do
        git -C "$tree" merge -q --no-edit -m "batch $batch: ${SHA[$t]}" "${SHA[$t]}" > /dev/null 2>&1 || { head=; break; }
      done
    fi
    [ -z "$head" ] || head=$(git -C "$tree" rev-parse --verify HEAD) || head=
    for t in "$@"; do
      [ -z "$head" ] || git -C "$tree" merge-base --is-ancestor "${SHA[$t]}" "$head" || head=
    done
  fi
  # A combination whose artifact toolchain set (leapmeta-key.py; land publishes each candidate's own) is not in the
  # shared data would fail the CI's language-server check for want of it: its halves run instead.
  local why=
  [ -n "$head" ] || why="could not merge these candidates onto main at ${base:0:12}"
  # The merge's generated call stubs must match their list (calls-check.py): two candidates' added calls merge as
  # text into stubs that point at other rows.
  if [ -n "$head" ] && [ "$n" != 1 ] && ! python3 -B "$repo/bench/gate/calls-check.py" "$tree" > "$dir/calls-check.txt"; then
    head= why="merges calls.rs into stubs that do not match calls.list (calls-check.txt)"
  fi
  # Every heartbeat site is in bench/gate/heartbeats.tsv, whose changes carry a reason (heartbeat-check.py).
  if [ -n "$head" ] && ! (cd "$tree" && python3 -B "$repo/bench/gate/heartbeat-check.py" check "$base") > "$dir/heartbeat-check.txt"; then
    head= why="changes heartbeat sites against bench/gate/heartbeats.tsv (heartbeat-check.txt)"
  fi
  if [ -n "$head" ] && [ "$n" != 1 ] &&
      [ ! -s "$HOME/code/leap-scratch/deps/leap/$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$head")/format" ]; then
    head= why="has no artifact toolchain set for these candidates together"
  fi
  progress "run ${dir##*/}: $n candidates ($(for t in "$@"; do echo "${SHA[$t]:0:12}"; done | paste -sd' '))${head:+ at ${head:0:12}}, its shards' logs in $dir"
  if [ -n "$head" ]; then
    GATE_SLOT=$slot GATE_ASKED=$asked GATE_STARTED=$(date +%s) bash "$(git -C "$tree" rev-parse --show-toplevel)/bench/gate/gate.sh" "$head" "$dir" \
      > "$dir.log" 2>&1 || status=$?
  else
    status=1
    printf 'gate FAILS: the merge queue batch %s %s\n' "$batch" "$why" > "$dir/verdict.txt"
  fi
  printf 'batch %s: %s candidates (%s)\n' "$batch" "$n" "$(for t in "$@"; do echo "${SHA[$t]:0:12}"; done | paste -sd' ')" >> "$dir/verdict.txt"
  progress "run ${dir##*/} $([ "$status" = 0 ] && echo passes || echo "fails: $(head -1 "$dir/verdict.txt")")"
  jq -nc --arg dir "$dir" --arg head "$head" --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" \
    --args '{dir: $dir, head: $head, pass: $pass, candidates: $ARGS.positional}' $(for t in "$@"; do echo "${SHA[$t]}"; done) >> "$runs"
  echo "$dir"
  return "$status"
}
# decide T...: runs the CI on the candidates T, halving a failing run of several; returns 0 when T's own run passed.
# A failed candidate gets its verdict at once. A passing one gets it as soon as nothing more can make it apart: a failed
# run whose halves both pass failed on their combination, so each candidate of one half is apart (APART) from each of
# the other's; a passing first half (SIBLING, set for the second half's call) waits for the second half's first run
# only, and its passes are final when that run fails, as they are once both halves have run. PASSED holds the passes
# not yet delivered, with their runs' directories.
declare -A PASSED
SIBLING=
decide() {
  local sibling=$SIBLING dir status=0 half t u s1=0
  SIBLING=
  dir=$(run "$@") || status=$?
  if [ "$status" = 0 ]; then
    for t in "$@"; do PASSED[$t]=$dir; done
    for t in $sibling; do
      for u in "$@"; do APART[$t]+="${SHA[$u]} "; APART[$u]+="${SHA[$t]} "; done
    done
    return 0
  fi
  deliver $sibling
  if [ $# = 1 ]; then
    finish "$1" "$status" "$dir"
    return 1
  fi
  half=$((($# + 1) / 2))
  decide "${@:1:$half}" || s1=1
  [ "$s1" = 1 ] || SIBLING="${*:1:$half}"
  decide "${@:$((half + 1))}" || true
  deliver "$@"
  return 1
}
# deliver T...: the verdicts of the candidates T whose passes wait in PASSED.
deliver() {
  local t
  for t in "$@"; do
    [ -n "${PASSED[$t]:-}" ] || continue
    finish "$t" 0 "${PASSED[$t]}"
    unset 'PASSED[$t]'
  done
}
# The candidates that merge onto the base together, in arrival order; one that conflicts with those before it is
# left out, its verdict saying so.
git -C "$tree" checkout -q --detach "$base"
merging=()
for t in "${riders[@]}"; do
  c=${SHA[$t]}
  if git -C "$tree" merge -q --no-edit -m "batch $batch: $c" "$c" > /dev/null 2>&1; then
    merging+=("$t")
  else
    files=$(git -C "$tree" diff --name-only --diff-filter=U | paste -sd' ')
    git -C "$tree" merge --abort
    rout=${OUT[$t]}
    printf 'gate FAILS at %s: it conflicts with the merge queue batch %s (main and the candidates before it) in: %s\n' \
      "$(echo "$c" | cut -c1-12)" "$batch" "$files" > "$rout/verdict.txt"
    finish "$t" 1
  fi
done
[ ${#merging[@]} = 0 ] || decide "${merging[@]}" || true
deliver "${merging[@]}"
jq -nc --arg batch "$batch" --argjson asked "$asked" --argjson started "$started" --argjson ended "$(date +%s)" \
  --slurpfile runs "$runs" --args \
  '{batch: $batch, asked: $asked, started: $started, ended: $ended, candidates: $ARGS.positional, runs: $runs}' \
  $(for t in "${riders[@]}"; do echo "${SHA[$t]}"; done) >> "$R/batches.jsonl"
cat "$out/verdict.txt"
exit "$own"
