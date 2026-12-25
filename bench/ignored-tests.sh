#!/usr/bin/env bash
# bench/ignored-tests.sh TREE OUT [TEST...]: the elaborator's tests that need the meta layer's Lean images, a snapshot or
# a test module, which a plain `cargo test` skips (#[ignore]), or with TESTs those of them so named. Each runs in a process
# of its own (the images and imports it loads are the process's), by its test executable from its package's directory as
# cargo runs it, over CompPoly: its shared snapshot as the imported environment, its packages' and the toolchain's
# libraries with TREE's LeapMeta build (RealizeTests built for the realization tests) as the Lean path, and that build
# as the tree lean-rt's verifier reads. The test executables are cargo's release test builds of TREE/leap's
# leap-elab (library and binaries) and lean-rt, in cargo's target directory (CARGO_TARGET_DIR when set). Into OUT:
# ignored.txt (a line `DIR EXECUTABLE TEST` per test), ignored/TEST.log (each test's output in libtest's form: a test
# whose process ended without its result line or, whatever it printed, with another exit status than 0, a crash or the
# 30-minute limit, failed), ignored/TEST.status (its exit status) and ignored.jsonl (a row per test, and whether it
# passed). Exits 1, without those two lists, when a build, a test executable's list of its tests or the snapshot fails:
# a list that lacks tests must not pass.
set -uo pipefail
tree=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
shift 2
fail() { echo "ignored-tests: $*" >&2; exit 1; }
rm -rf "$out/ignored" "$out/ignored.txt" "$out/ignored.jsonl"
mkdir -p "$out/ignored"
s=${SCRATCH:-$HOME/code/leap-scratch}
image=$tree/leap/lean-meta/.lake/build/lib/lean
lib=$(cat "$s/verif-elab/comppoly-env/lean-path.txt") || fail "no Lean path of CompPoly's environment"
tmp=$(mktemp -d /tmp/leap-ignored.XXXXXX) || exit 1
trap 'rm -rf "$tmp"' EXIT
(cd "$tree/leap/lean-meta" && lake build RealizeTests) > "$out/realize-tests.log" 2>&1 || fail "building RealizeTests failed; see $out/realize-tests.log"
(cd "$tree/leap" && cargo test --release -q --lib --bins --no-run --message-format=json &&
  cargo test --release -q --manifest-path lean-rt/Cargo.toml --no-run --message-format=json) > "$tmp/messages" 2> "$out/ignored-build.log" ||
  fail "building the test executables failed; see $out/ignored-build.log"
jq -r 'select(.executable != null and .profile.test) | (.manifest_path | rtrimstr("/Cargo.toml")) + " " + .executable' \
  "$tmp/messages" > "$tmp/executables" || fail "cargo's messages do not parse"
while read -r dir exe; do
  "$exe" --list --ignored > "$tmp/list" 2>> "$out/ignored-build.log" || fail "$exe does not list its tests; see $out/ignored-build.log"
  while read -r t; do
    if [ -z "${1:-}" ] || printf '%s\n' "$@" | grep -qxF -- "$t"; then echo "$dir $exe $t"; fi
  done < <(sed -n 's/: test$//p' "$tmp/list")
done < "$tmp/executables" > "$tmp/ignored.txt"
snap=$s/snap/comppoly
want=$(python3 -B "$tree/bench/snap-schema.py" tree "$tree") || fail "no snapshot schema of $tree"
have=$(python3 -B "$tree/bench/snap-schema.py" published "$s")
if [ "$have" != "$want" ]; then
  bin=$(cd "$tree/leap" && cargo build --release -q --bin leap-elab --message-format=json 2>> "$out/ignored-build.log" |
    jq -r 'select(.executable != null and .target.name == "leap-elab" and .profile.test == false) | .executable' | tail -n 1)
  mkdir -p "$tmp/snap"
  if [ -n "$bin" ] && "$bin" build-env "$s/verif-elab/comppoly-env/modules" "$s/verif-elab/comppoly-env/meta" "$tmp/snap/comppoly" > "$out/snap-rebuild.log" 2>&1; then
    snap=$tmp/snap/comppoly
  else
    fail "rebuilding CompPoly snapshot for schema $want (published $have) failed; see $out/snap-rebuild.log"
  fi
fi
mv "$tmp/ignored.txt" "$out/ignored.txt"
# passed TEST: whether TEST's process ended well and libtest said that it passed.
passed() { [ "$(cat "$out/ignored/$1.status" 2> /dev/null)" = 0 ] && grep -qxF "test $1 ... ok" "$out/ignored/$1.log"; }
# Of a test that did not pass, though libtest did not say so, the log ends as libtest's would, with the failure as its
# last result: validate-part.sh takes a test's last one. What the test printed is indented, as it may look like one.
ignored_test() {
  local log=$out/ignored/$3.log status=0
  (cd "$1" && LEAP_LEAN_PATH="$lib:$image" LEAP_PROOF_SNAPSHOT=$snap LEAP_TEST_SNAPSHOT=$snap \
    LEAP_VERIFY_LIB=$image TMPDIR=$tmp timeout 1800 "$2" --ignored --exact "$3") > "$log" 2>&1 || status=$?
  echo "$status" > "$out/ignored/$3.status"
  passed "$3" || grep -qxF "test $3 ... FAILED" "$log" ||
    { tail -40 "$log" | sed 's/^/  /' > "$log.tail"; printf '\n---- %s stdout ----\nexit %s, without a test that passed:\n' "$3" "$status";
      cat "$log.tail"; printf '\nfailures:\ntest %s ... FAILED\n' "$3"; rm "$log.tail"; } >> "$log"
}
export -f passed ignored_test
export lib image s snap tmp out
xargs -a "$out/ignored.txt" -L 1 -P "$(( ($(nproc) + 1) / 2 ))" bash -c 'ignored_test "$@"' _
while read -r _ _ t; do
  if passed "$t"; then pass=true; else pass=false; fi
  jq -nc --arg test "$t" --argjson pass "$pass" '{test: $test, pass: $pass}'
done < "$out/ignored.txt" > "$out/ignored.jsonl"
