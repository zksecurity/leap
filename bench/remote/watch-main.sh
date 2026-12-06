#!/usr/bin/env bash
# watch-main.sh: the validation lane. Every minute, when origin/main's head has no validation with a board yet (a run
# that was stopped is followed by another, at most three), none is running and the current generation of the shared
# data matches the head's exporter and snapshot schema (otherwise the head waits for the matching generation and
# the journal says so once), validates it with lane.sh (from a
# temporary worktree at the head, as systemd user unit validate-lane-SHORT) into
# ~/code/leap-scratch/validate/MMDD-HHMM-SHORT. Every five minutes it fast-forwards the shared checkout ~/code/leap,
# whose bench/remote scripts the workers run, to origin/main. Every ten minutes it keeps the host's disk above 350 GB
# free (host-disk.sh), warns when the plan's compute runs low (budget_warn), updates the progress dashboard
# (dashboard/collect.py) and measures stock's baselines again when stale
# (stock_baselines) and writes the day's Boat spend per VM and role (spend); every minute it keeps the pool's VMs'
# lifetimes long (pool_keepalive) and stops the pool's and the kernel team's VMs that idled (stop_idle;
# a lease or vm-wake resumes one); every five minutes it records whether each worker and kernel VM is busy
# (busy_sample, for the spend table's idle hours); it keeps main's artifact toolchain set published (leap_set) and over
# main's own Lean core (leap_core), and prunes the sets nothing reads any more (leap_prune); and it
# queues each new tip of origin/kernel-metatheory for the kernel proof's release audit (kernel-audit.sh). Runs as the
# user service validate-watch.
# stock_baselines: stock's baselines whose stored measurement is stale (its key differs: the guards, the project's pins,
# the measuring scripts changed) measured again, each kind in a user unit of its own: stock's peak memory on each
# project's guard closure (stock-guard-memory.py, on a whole xlarge VM as validation's file builds run, into ~/code/leap-scratch/baseline-run/guard-memory),
# the baseline of validation's guard-closure memory; and stock's kernel check of each project (stock-kernel.sh, on an
# xlarge, into baseline-run/kernel).
# A measurement that fails leaves DIR.failed (DIR the kind's output directory: its log is DIR.log) naming the stale keys
# it measured, and is not started again for those keys: it runs again once they change (a fix to the measuring script
# changes its key). Its failure is told once, as an event in the infra thread (DIR.failed.told).
# baseline UNIT DIR STALE CMD...: CMD... (its output in DIR.log) as the user unit UNIT for the stale measurements STALE
# (`project:key ...`), unless DIR.failed holds STALE.
baseline() {
  local unit=$1 dir=$2 stale=$3 inbox
  shift 3
  if [ "$(cat "$dir.failed" 2> /dev/null)" = "$stale" ]; then
    if [ ! -e "$dir.failed.told" ]; then
      inbox=$R/jobs/inbox/$(cat "$R/kernel-audit/infra")
      mkdir -p "$inbox"
      jq -nc --arg unit "$unit" --arg log "$dir.log" --arg stale "$stale" --arg tail "$(tail -n 15 "$dir.log")" \
        '{event: "stock baseline failed", unit: $unit, log: $log, stale: $stale, logTail: $tail}' > "$inbox/$unit-failed.json"
      job_wake "$(cat "$R/kernel-audit/infra")" || true
      touch "$dir.failed.told"
    fi
    return 0
  fi
  # A unit of an earlier launcher left failed would refuse the name.
  systemctl --user reset-failed "$unit" 2> /dev/null || true
  systemd-run --user --unit="$unit" --collect -q -E PATH="$PATH" -E HOME="$HOME" -E REMOTE_TYPE=xlarge -p WorkingDirectory="$HOME/code/leap" \
    bash -c 'dir=$1 stale=$2; shift 2
      if "$@" > "$dir.log" 2>&1; then rm -f "$dir.failed" "$dir.failed.told"; else echo "$stale" > "$dir.failed"; rm -f "$dir.failed.told"; fi' \
    _ "$dir" "$stale" "$@" || true
}

stock_baselines() {
  local repo=$HOME/code/leap s=$HOME/code/leap-scratch p k stale
  if ! systemctl --user is-active -q stock-guard-memory; then
    stale=()
    for p in aeneas comppoly compstark; do
      k=$(python3 -B "$repo/bench/file-build/stock-guard-memory.py" key "$p")
      [ "$k" = "$(jq -r .key "$s/baseline-run/guard-memory/$p.json" 2> /dev/null)" ] || stale+=("$p:$k")
    done
    [ "${#stale[@]}" = 0 ] || baseline stock-guard-memory "$s/baseline-run/guard-memory" "${stale[*]}" \
      "$repo/bench/remote/remote-run" python3 -B bench/file-build/stock-guard-memory.py measure "$s/baseline-run/guard-memory" "${stale[@]%%:*}"
  fi
  if ! systemctl --user is-active -q stock-kernel; then
    stale=()
    for p in aeneas comppoly compstark; do
      k=$("$repo/bench/file-build/stock-kernel.sh" key "$p")
      [ "$k" = "$(cat "$s/baseline-run/kernel/$p.key" 2> /dev/null)" ] || stale+=("$p:$k")
    done
    [ "${#stale[@]}" = 0 ] || baseline stock-kernel "$s/baseline-run/kernel" "${stale[*]}" \
      "$repo/bench/remote/remote-run" bench/file-build/stock-kernel.sh "$s/baseline-run/kernel" "${stale[@]%%:*}"
  fi
}

# spend: today's Boat spend table (spend.py), and in the first three hours of a UTC day yesterday's again, while Boat's
# wallet total for it settles.
spend() {
  local repo=$HOME/code/leap
  python3 -B "$repo/bench/remote/spend.py" > /dev/null || true
  [ "$(date -u +%H)" -ge 3 ] || python3 -B "$repo/bench/remote/spend.py" "$(date -ud yesterday +%F)" > /dev/null || true
}

# leap_set: the complete artifact toolchain set origin/main's head reads (deps/leap/DIR, leapmeta-key.py), when no
# published generation has it (a landing made before land's own check refreshed its set): refreshed from the newest
# published set (leap-refresh.sh, as user unit leap-set-refresh, on a worker VM without the write lock) and published
# under shared-write, so that main never long expects a set no generation has.
leap_set() {
  local repo=$HOME/code/leap s=$HOME/code/leap-scratch head dir prev tree out
  systemctl --user is-active -q leap-set-refresh && return 0
  head=$(git -C "$repo" rev-parse origin/main)
  dir=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$head") && [[ $dir =~ ^[0-9a-f]{64}$ ]] || return 0
  [ ! -s "$GENERATIONS/$(shared_generation)/deps/leap/$dir/format" ] || return 0
  prev=$(ls -td "$s"/deps/leap/*/ 2> /dev/null | while read -r d; do [ -s "$d/format" ] && [ -s "$d/producer-revision" ] && { echo "${d%/}"; break; }; done)
  [ -n "$prev" ] || { say "main's artifact toolchain set deps/leap/$dir is missing and no published set can refresh it"; return 0; }
  say "main's artifact toolchain set deps/leap/$dir is missing; refreshing it from $prev"
  tree=$s/leap-set-refresh/tree out=$s/leap-set-refresh/out
  mkdir -p "$s/leap-set-refresh"
  [ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$head"
  git -C "$tree" checkout -q --detach -f "$head"
  systemd-run --user --unit=leap-set-refresh --collect -q -p RuntimeMaxSec=7200 -p WorkingDirectory="$tree" -E PATH="$PATH" -E HOME="$HOME" \
    bash -c 'rm -rf "$1" && REMOTE_EXCLUSIVE=1 bench/remote/remote-run bench/remote/leap-refresh.sh "$1" "$2" && bench/remote/shared-write bench/remote/leap-publish.sh "$1/leapmeta/set" "$3"' \
    _ "$out" "$prev" "$dir" || true
}

# leap_core: when the published artifact toolchain set origin/main's head reads lacks the Lean core the head builds (its
# core-key differs from the head's, leapmeta-key.py core), the dependency validation at the head (user service
# validate-deps: deps-run.sh then runs the core, lean and leap parts and the sets over them, and publishes them
# together), once per head (R/leap-core-head), one run at a time and at most one start every four hours (a run takes
# about 75 minutes on the deps xlarge; the one after catches up to main's head then).
leap_core() {
  local repo=$HOME/code/leap s=$HOME/code/leap-scratch head dir
  systemctl --user is-active -q validate-deps.service && return 0
  head=$(git -C "$repo" rev-parse origin/main)
  [ "$(cat "$R/leap-core-head" 2> /dev/null)" != "$head" ] || return 0
  [ -z "$(find "$R/leap-core-head" -mmin -240 2> /dev/null)" ] || return 0
  dir=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$head") && [[ $dir =~ ^[0-9a-f]{64}$ ]] || return 0
  [ -s "$s/deps/leap/$dir/format" ] || return 0
  [ "$(cat "$s/deps/leap/$dir/core-key" 2> /dev/null)" != "$(python3 -B "$repo/bench/remote/leapmeta-key.py" core "$head")" ] || return 0
  say "main's artifact toolchain set deps/leap/$dir lacks main's Lean core; rebuilding it at ${head:0:12} (validate-deps)"
  echo "$head" > "$R/leap-core-head"
  systemctl --user start --no-block validate-deps.service || true
}

# leap_prune: the artifact toolchain sets nothing reads any more (leap-prune.py) removed under shared-write, as user unit
# leap-set-prune, so that the next generation, which the pool's VMs mirror, lacks them.
leap_prune() {
  local repo=$HOME/code/leap
  systemctl --user is-active -q leap-set-prune && return 0
  [ -n "$(python3 -B "$repo/bench/remote/leap-prune.py" list 2> /dev/null)" ] || return 0
  systemd-run --user --unit=leap-set-prune --collect -q -p WorkingDirectory="$repo" -E PATH="$PATH" -E HOME="$HOME" \
    "$repo/bench/remote/shared-write" python3 -B "$repo/bench/remote/leap-prune.py" prune || true
}

# wake_sweep: remote-job's wake in the background, one at a time: its webhook tries take minutes when hooks fail, which
# would hold up the idle stops and validations of this loop.
wake_sweep() {
  ( flock -n 9 || exit 0; "$REMOTE_DIR/remote-job" wake ) 9>> "$R/jobs/wake.lock" > /dev/null 2>&1 &
}

main() {
  local repo=$HOME/code/leap v=$HOME/code/leap-scratch/validate VALIDATE_EVERY=10800 last due head short running out runs boards n=0 ff_said= err mismatch why inputs_said=
  source "$repo/bench/remote/lib.sh"
  while :; do
    n=$((n + 1))
    [ $((n % 10)) != 1 ] || { budget_warn; "$REMOTE_DIR/host-disk.sh" || true; python3 -B "$repo/bench/dashboard/collect.py" > /dev/null || true; stock_baselines; spend; "$REMOTE_DIR/remote-job" gc || true; python3 -B "$REMOTE_DIR/deps-prune.py" > /dev/null || true; leap_prune; wake_sweep; }
    pool_keepalive
    stop_idle
    [ $((n % 5)) != 3 ] || busy_sample &
    leap_set
    leap_core
    git -C "$repo" fetch -q origin || true
    "$REMOTE_DIR/kernel-audit.sh" tick || true
    # Workers run remote-run and land from this checkout: every five minutes it is fast-forwarded to origin/main when it
    # is on main without changes to tracked files; when it cannot be, the journal says why (once per head and reason).
    # A detached HEAD without changes to tracked files (someone checked out origin/main) goes back on main first, when
    # it and main are both on origin/main's history.
    if [ $((n % 5)) = 1 ]; then
      local why=
      if ! git -C "$repo" symbolic-ref -q HEAD > /dev/null && [ -z "$(git -C "$repo" status --porcelain --untracked-files=no)" ] &&
        git -C "$repo" merge-base --is-ancestor HEAD origin/main && git -C "$repo" merge-base --is-ancestor main origin/main; then
        git -C "$repo" switch -q main && echo "put $repo back on main from a detached HEAD"
      fi
      if [ "$(git -C "$repo" symbolic-ref -q --short HEAD)" != main ]; then
        why="it is not on main"
      elif [ -n "$(git -C "$repo" status --porcelain --untracked-files=no)" ]; then
        why="it has changes to tracked files"
      elif ! err=$(git -C "$repo" merge -q --ff-only origin/main 2>&1); then
        why="git merge --ff-only failed: ${err//$'\n'/ }"
      fi
      [ -z "$why" ] || [ "$why $(git -C "$repo" rev-parse origin/main)" = "${ff_said:-}" ] ||
        { echo "not fast-forwarding $repo to origin/main: $why"; ff_said="$why $(git -C "$repo" rev-parse origin/main)"; }
    fi
    head=$(git -C "$repo" rev-parse origin/main)
    short=${head:0:9}
    # Validations in flight: this lane's units and those of validations started by hand (validate-SHORT).
    running=$(systemctl --user list-units --state=active --plain --no-legend 'validate-*' | grep -cE '^validate-(lane-)?[0-9a-f]+\.service' || true)
    # A lane that changed nothing in its run for an hour is stuck: it is stopped, and its revision runs again, taking
    # over the parts it completed (remote/validate.sh).
    for out in $(cat "$v"/.lane-*.out 2>/dev/null); do
      short=${out##*-}
      systemctl --user is-active -q "validate-lane-$short" || continue
      [ $(( $(date +%s) - $(find "$out" -type f -printf '%T@\n' 2>/dev/null | sort -n | tail -1 | cut -d. -f1) )) -lt 3600 ] && continue
      echo "stopping validate-lane-$short: nothing in $out changed for an hour"
      systemctl --user stop "validate-lane-$short"
    done
    short=${head:0:9}
    # The head is taken by a run with its board, or by three runs. A run starts at most every VALIDATE_EVERY seconds
    # (from the last one's start, its revision file): the CI gates each landing and the nightly builds everything, so
    # validation measures batches of landings (speed, memory and the suites the CI samples), and its VMs stop between.
    runs=$(grep -lxF "$head" "$v"/*/revision 2>/dev/null | wc -l)
    last=$(ls -d "$v"/[0-9][0-9][0-9][0-9]-[0-9][0-9][0-9][0-9]-*/revision 2>/dev/null | xargs -r stat -c %Y | sort -n | tail -1)
    due=1
    [ $(( $(date +%s) - ${last:-0} )) -ge "$VALIDATE_EVERY" ] || due=
    # A pause (remote/validate-paused-until: Unix seconds, for a day's spend) holds new runs until then.
    [ "$(date +%s)" -ge "$(cat "$R/validate-paused-until" 2>/dev/null || echo 0)" ] || due=
    boards=$(for r in $(grep -lxF "$head" "$v"/*/revision 2>/dev/null); do [ -e "$(dirname "$r")/passes.txt" ] && echo x; done | wc -l)
    # Keep the generation alive until the lane pins it. Checks must precede creation of a run.
    # The validation VMs serve the other lanes' shared jobs between validations, and a waiting validation's leases go
    # ahead of theirs; a bisection (validate-bisect-SHORT) runs beside the next validation, its probes on the worker VMs.
    if [ -n "$due" ] && [ "$boards" = 0 ] && [ "$runs" -lt 3 ] && [ "$running" -lt 1 ] && shared_pin; then
      if ! mismatch=$(shared_validation_check "$head" 2>&1); then
        why="waits for a matching shared generation"
        if shared_regenerating; then why="$why while a regeneration runs"; fi
        if [ "$short $SHARED_PINNED $mismatch" != "$inputs_said" ]; then
          echo "not validating $short yet: $why ($mismatch)"
          inputs_said="$short $SHARED_PINNED $mismatch"
        fi
        shared_unpin
        sleep 60
        continue
      fi
      out=$v/$(date +%m%d-%H%M)-$short
      echo "$out" > "$v/.lane-$short.out"
      # Four hours at most, however it progresses.
      systemd-run --user --unit="validate-lane-$short" --collect -p RuntimeMaxSec=14400 -E PATH="$PATH" -E HOME="$HOME" -E REMOTE_SHARED_GENERATION="$SHARED_PINNED" bash -c '
        wt=$(mktemp -d /tmp/lane.XXXXXX)
        git -C "$1" worktree add -q --detach "$wt" "$2"
        "$wt/bench/remote/lane.sh" "$2" "$3"
        status=$?
        git -C "$1" worktree remove --force "$wt"
        exit $status' lane "$repo" "$head" "$out"
      echo "validating $short in $out"
      # The unit's validate.sh writes OUT/revision, which marks the head as taken.
      until [ -e "$out/revision" ] || ! systemctl --user is-active -q "validate-lane-$short"; do sleep 5; done
      shared_unpin
    fi
    sleep 60
  done
}
main "$@"
exit
