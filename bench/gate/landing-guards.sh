#!/usr/bin/env bash
# The static checks on a candidate merged with its target, shared by land and PR checks.
set -euo pipefail
remote=$(dirname "$(readlink -f "$0")")
checked=$1 head=$2
python3 -B "$remote/reverts.py" "$checked" "$head" || exit 1
# Generated call stubs (calls.rs) that a text merge of two sides' calls left pointing at other rows compile, and
# fail at run time.
python3 -B "$remote/../gate/calls-check.py" "$head" >&2 ||
  { echo "land: after the merge, calls.rs does not match calls.list (above): regenerate it on your VM, commit, push and run land again" >&2; exit 1; }
# Lean constructor layouts and field offsets assumed by views.rs and hand-written Rust accesses must match the target toolchain.
if [ -n "$(git diff --name-only "$checked" "$head" -- leap/lean-meta/lean-toolchain leap/src leap/lean-rt/src leap/lean-native/src bench/gate/lean-layouts.py bench/gate/lean-layouts.tsv)" ]; then
  python3 -B "$remote/../gate/lean-layouts.py" check "$head" >&2 ||
    { echo "land: Lean layout check failed (above): prefer generated views in views.rs, or update bench/gate/lean-layouts.tsv for this Lean version" >&2; exit 1; }
fi
# The heartbeat ratchet: every place leap charges, counts, sets or reads heartbeats is in bench/gate/heartbeats.tsv,
# whose changes carry a reason naming lab/ideas/heartbeats.md and go through the orchestrator.
python3 -B "$remote/../gate/heartbeat-check.py" check "$checked" "$head" >&2 ||
  { echo "land: the heartbeat sites changed (above): heartbeat differences are fixed by the proper metric, never by tuning a charge for a case; ask the orchestrator" >&2; exit 1; }
# Shell scripts that do not parse fail only when something runs them, often a nightly hours after the landing.
python3 -B "$remote/../gate/shell-syntax.py" "$head" ||
  { echo "land: after the merge, these shell scripts do not parse (above): fix them and push again" >&2; exit 1; }
# The unsafe ratchet: no Rust file of the elaborator's crates has more `unsafe` sites or raw-object idioms than main's
# budget table gives it (a new file 0). A landing that lowers a count lowers its budget at the push (lower_budget).
over=$(python3 -B "$remote/../gate/unsafe-budget.py" check "$checked" "$head") || {
  echo "land: these files have more Rust \`unsafe\` sites or raw-object idioms (inc(, dec(, as O, .raw(), from_raw(, ctor_get() than their budget in bench/gate/unsafe-budget.tsv, which only the orchestrator raises: use the typed layer (Obj, Ref, views, prim!) instead, or ask the orchestrator for an exception:" >&2
  echo "$over" >&2
  exit 1
}
# Raw std::thread::scope allow-list: on macOS, std::thread::scope parks the calling thread and poisons later
# fork() with SIGTRAP. Non-test raw std::thread::scope sites must use leap_sys::process::scope or be allow-listed
# in bench/gate/thread-scopes.tsv with a reason confirming they never precede fork().
python3 -B "$remote/../gate/thread-scope-check.py" check "$checked" "$head" >&2 ||
  { echo "land: raw std::thread::scope sites do not match bench/gate/thread-scopes.tsv (above): use leap_sys::process::scope, or allow-list post-fork sites in bench/gate/thread-scopes.tsv" >&2; exit 1; }
# Non-test thread_local! audit table: every thread_local! under leap/ must be audited as either per-thread
# (safe across cooperative fiber switches) or per-fiber (swapped in swap_context or Host::switch_task).
python3 -B "$remote/../gate/thread-local-check.py" check "$checked" "$head" >&2 ||
  { echo "land: non-test thread_local! statics under leap/ do not match bench/gate/thread-locals.tsv (above): audit each new static as per-thread or swap it per-fiber" >&2; exit 1; }
# Lean-version drift: no-op on same-version PRs; on a cross-version merge or toolchain bump, requires every
# drifting override, view, port and option to be reviewed in bench/gate/lean-drift.tsv.
python3 -B "$remote/../gate/lean-drift.py" check "$checked" "$head" >&2 ||
  { echo "land: cross-version merge or toolchain change has unreviewed Lean-version drift (above): inspect each item against the target Lean version and record it in bench/gate/lean-drift.tsv" >&2; exit 1; }
# Lean patch table: validates leap/lean-meta/lean-patches.tsv and compares installed stock toolchains.
# When the table or lean-toolchain changed, every listed stock toolchain must be installed so the comparison runs.
patch_flags=()
if [ -n "$(git diff --name-only "$checked" "$head" -- leap/lean-meta/lean-patches.tsv leap/lean-meta/lean-toolchain)" ]; then
  patch_flags+=(--require-installed)
fi
python3 -B "$remote/../gate/lean-patches.py" "${patch_flags[@]}" "$head" >&2 ||
  { echo "land: leap/lean-meta/lean-patches.tsv failed validation (above)" >&2; exit 1; }
# Lean C ABI parity across leap-elab (capi.rs), the interpreter (externs.rs), and executables (exe_lean_h.rs).
abi_flags=()
if [ -n "$(git diff --name-only "$checked" "$head" -- leap/lean-sysroot/include/lean/lean.h leap/lean-meta/lean-toolchain leap/lean-rt/src/capi.rs leap/lean-rt/src/externs.rs leap/src/elab/lean_meta/externs.rs leap/lean-native/src/exe_lean_h.rs)" ]; then
  abi_flags+=(--require-installed)
fi
python3 -B "$remote/../gate/lean-h-abi.py" "${abi_flags[@]}" "$head" >&2 ||
  { echo "land: Lean C ABI parity check failed (above): update capi.rs, externs.rs, or exe_lean_h.rs for every lean.h export/inline" >&2; exit 1; }
# Lean constant names referenced in Rust must exist in the target stock toolchain (catches version renames and typos).
if [ -n "$(git diff --name-only "$checked" "$head" -- leap/lean-meta/lean-toolchain leap/src leap/lean-rt/src leap/lean-native/src bench/gate/lean-consts.py)" ]; then
  python3 -B "$remote/../gate/lean-consts.py" "$head" >&2 ||
    { echo "land: Lean constant names in Rust do not exist in the target toolchain (above): update the names for this Lean version" >&2; exit 1; }
fi
