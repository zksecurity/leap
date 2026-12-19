#!/usr/bin/env bash
# The checks of a checked-out commit that precede run.sh's build. Usage: prebuild.sh BUILD
# Run from kernel/verification/refinement. Logs go to BUILD. On the first failure the message is printed and the
# exit status is 1 for a failed check and 2 for a failed setup.
set -uo pipefail
[[ $# == 1 && -d $1 ]] || exit 2
build=$1
fail() {
  echo "$1"
  exit "$2"
}
python3 -I ../audit/fixtures/imports.py >"$build/import-controls.log" 2>&1 ||
  fail "Proof import control failed; see build/import-controls.log" 1
python3 -I ../audit/check-imports.py HEAD >"$build/imports.log" 2>&1 ||
  fail "Proof import coverage failed; see build/imports.log" 1
python3 -I ../audit/fixtures/image.py >"$build/image-controls.log" 2>&1 ||
  fail "End-statement identity control failed; see build/image-controls.log" 1
python3 -I ../audit/check-image.py HEAD >"$build/image.log" 2>&1 ||
  fail "End-statement kernel identity failed; see build/image.log" 1
python3 -I ../audit/fixtures/statement-files.py >"$build/statement-controls.log" 2>&1 ||
  fail "Statement-file control failed; see build/statement-controls.log" 1
python3 -I ../audit/check-statement-files.py HEAD >"$build/statement-files.log" 2>&1 ||
  fail "Statement files differ from the reviewed declarations; see build/statement-files.log" 1
python3 -I ../audit/fixtures/closure-stamp.py >"$build/closure-stamp-controls.log" 2>&1 ||
  fail "Closure-stamp control failed; see build/closure-stamp-controls.log" 1
python3 -I ../audit/check-closure-stamp.py HEAD >"$build/closure-stamp.log" 2>&1 ||
  fail "The closure stamp is not current; see build/closure-stamp.log" 1
python3 -I ../audit/fixtures/host-graph.py >"$build/host-graph-controls.log" 2>&1 ||
  fail "Host graph control failed; see build/host-graph-controls.log" 1
python3 -I ../audit/fixtures/inputs.py >"$build/inputs-controls.log" 2>&1 ||
  fail "A checked input lies outside inputs.txt; see build/inputs-controls.log" 1
