#!/usr/bin/env bash
# bench/gate/stock-olean.sh OUT: the CI's cases of stock .olean reuse (shard-core-tests.sh runs it), each a `leap build`
# from a fresh HOME over Lake's own build of the project, leap's cache out of reach; OUT/results.jsonl gets a row per
# case, {case, pass, detail}, which verdict.py checks (every case present and passing).
#   convert     bench/gate/stock-olean/tiny: every module converted, stock's messages replayed; a rebuild does nothing
#   edit        then an edit of Tiny/B.lean: it builds from source, the rest from the cache, without Lake's check
#   no-olean    then `--no-olean`: every module built by leap, none of the cache's conversions taken
#   mix-undefined  a call no import defines, one of a declaration with no compiled code (LEAP_TEST_IR_USE), ones of
#                  functions stock's build of the import has no compiled code of (LEAP_TEST_STOCK_IR_DROP), and ones
#                  over a damaged stock .olean of the import: refused
#   mix-again   a second build of the mix project: nothing built or converted again
#   dep-set     the mixing rule over a dependency package leap built (bench/gate/stock-olean/dep): calls of its
#               declaration and its _redArg form convert, and run
#   mix-*       the mixing rule (bench/gate/stock-olean/mix): over a Mix.A and a module Mix.ModA leap built, modules
#               that use their declarations, their boxed and reduced-arity (_redArg) forms, in calls and closures (from a
#               module importing a module too), an auxiliary theorem, and auxiliary definitions that are stock's
#               (mentioned, its own or a module's leap built over a conversion, or called: one of a hygienic name)
#               convert, and run; ones that call a specialisation its compiler made, or mention an auxiliary definition
#               stock's build has another of (LEAP_TEST_STOCK_AUX_OTHER), are refused
#   overwritten one .olean's bytes changed in place: refused for its hash, the module built from source
#   truncated   one .olean cut short: the same
#   foreign     one .olean's header naming another Lean build, the hashes its build recorded updated to its bytes:
#               refused for the header, the module built from source
#   fault-P     the conversion aborted at phase P (read, decode, records, install; LEAP_TEST_OLEAN_FAULT): the build
#               completes, every module from source, the abort the reason given
#   mathlib     the closure of Mathlib.Logic.Equiv.Array and Mathlib.Computability.TuringMachine.ToPartrec (whose
#               `compile_inductive%` definitions name its inductive types in their `all`) in the shared Mathlib
#               checkout's own build (`lake exe cache get`): over a toolchain set of this revision's Lean core every module
#               converted, over one of an earlier core every module converted or refused with a reason, at least 870
set -uo pipefail
out=$(realpath -m "$1")
repo=$(pwd)
source "$repo/bench/lean-version.sh"
S=$HOME/code/leap-scratch
BIN=$repo/elab/target/release/leap-elab
TC=$HOME/.elan/toolchains/$LEAN_ELAN/bin
set=$S/deps/leap/$(python3 -B bench/remote/leapmeta-key.py dir HEAD)
w=/tmp/gate-stock-olean
rm -rf "$out" "$w"; mkdir -p "$out" "$w"
trap 'rm -rf "$w"' EXIT
results=$out/results.jsonl
row() { python3 -c 'import json, sys; print(json.dumps({"case": sys.argv[1], "pass": sys.argv[2] == "1", "detail": sys.argv[3]}))' "$@" >> "$results"; }
# A `leap build` in DIR with the HOME of HOME_NAME (by default NAME, a fresh one), its output in OUT/NAME.log; the leap
# cache out of reach.
build() {
  local name=$1 dir=$2 home=$w/home-${HOME_NAME:-$1}; shift 2
  mkdir -p "$home/.cache/leap/toolchains"
  ln -sfn "$set" "$home/.cache/leap/toolchains/$LEAN_ELAN"
  (cd "$dir" && HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    bash -c 'exec -a leap "$0" "$@"' "$BIN" build "$@") > "$out/$name.log" 2>&1
}
# The rows of the build in DIR converted from stock's .olean files, and all its rows.
converted() { cat "$1"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"olean":true'; }
rows() { cat "$1"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"module"'; }
refused() { grep -h "$2: its stock .olean is not used" "$out/$1.log" "$w/$1"/.lake/leap/*.log 2>/dev/null | head -1; }
cp -r bench/gate/stock-olean/tiny "$w/base"
(cd "$w/base" && "$TC/lake" build) > "$out/lake.log" 2>&1 || { row lake 0 "lake build of the tiny project failed"; exit 1; }
A=.lake/build/lib/lean/Tiny/A

cp -r "$w/base" "$w/convert"
build convert "$w/convert"; code=$?
n=$(converted "$w/convert")
s=$(date +%s%N); HOME_NAME=convert build convert-again "$w/convert"; again=$?; ms=$(( ($(date +%s%N) - s) / 1000000 ))
# Lake's log of the stock build is replayed: Tiny.B's `#eval`.
grep -q "info: Tiny/B.lean:.*55" "$out/convert.log"; replayed=$?
[ $code = 0 ] && [ "$n" = 3 ] && [ $replayed = 0 ] && [ $again = 0 ] && ! grep -q "Built Tiny" "$out/convert-again.log"
row convert $(( $? == 0 )) "exit $code, $n of 3 converted, messages $([ $replayed = 0 ] && echo replayed || echo missing); rebuild exit $again in $ms ms"
# An edit over the conversions the cache kept: the edited module builds from source, the others come from the cache,
# and Lake's check of the stock .olean files does not run (none is both up to date and missing from the cache).
cp -r "$w/convert" "$w/edit"
echo '-- an edit' >> "$w/edit/Tiny/B.lean"
s=$(date +%s%N); HOME_NAME=convert build edit "$w/edit"; code=$?; ms=$(( ($(date +%s%N) - s) / 1000000 ))
b=$(grep -h '"module":"Tiny.B"' "$w/edit"/.lake/leap/*/status.jsonl)
[ $code = 0 ] && ! grep -q "Converting" "$out/edit.log" && [[ $b == *'"status":"built"'* && $b != *'"olean":true'* ]]
row edit $(( $? == 0 )) "exit $code in $ms ms; $(grep -c Converting "$out/edit.log") Converting lines; Tiny.B: ${b:0:80}"

# The mixing rule, over an import leap built: bench/gate/stock-olean/mix's Mix.A built by leap alone, then the rest
# converted over it with the same cache. Mix.Run is edited, so that leap builds it and runs Mix.Pos's converted code.
cp -r bench/gate/stock-olean/mix "$w/mix-base"
(cd "$w/mix-base" && "$TC/lake" build) > "$out/mix-lake.log" 2>&1 || { row mix 0 "lake build of the mix project failed"; exit 1; }
cp -r "$w/mix-base" "$w/mix"
echo '-- an edit' >> "$w/mix/Mix/Run.lean"
HOME_NAME=mix build mix-a "$w/mix" --no-olean Mix.A Mix.ModA; a=$?
build mix "$w/mix"; code=$?
mrow() { grep -h "\"module\":\"$1\"" "$w/mix"/.lake/leap/build/status.jsonl; }
taken() { [[ $(mrow "$1") == *'"olean":true'* ]]; }
refused_for() { [[ $(refused mix "$1") == *"$2"* ]]; }
state() { taken "$1" && echo converted || echo "built: $(refused mix "$1" | sed 's/.*not used: //' | cut -c1-120)"; }
# What Mix.Pos's compiled code calls, in stock's build: A's declaration `scale` and the boxed form `bump._boxed`.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Pos useScale bumpFns 2>&1)
[ $a = 0 ] && [ $code = 0 ] && ! taken Mix.A && taken Mix.Pos && taken Mix.Thm \
  && [[ $uses == *"useScale: #[scale"* && $uses == *"bumpFns: #[bump._boxed]"* ]]
row mix-taken $(( $? == 0 )) "exit $a, $code; Mix.A $(taken Mix.A && echo converted || echo leap-built); Mix.Pos $(state Mix.Pos), calling ${uses//$'\n'/; }; Mix.Thm $(state Mix.Thm)"
grep -q '27, \[2, 3\], 5, \[8, 7\], 4, "a", "b", 1, \[2\]' "$out/mix.log" && grep -q "info: Mix/Run.lean:.*report 3" "$out/mix.log" && grep -q "info: Mix/Run.lean:.*\[11, 21\]" "$out/mix.log" && ! taken Mix.Run
row mix-run $(( $? == 0 )) "Mix.Run $(state Mix.Run); $(grep -h 'info: Mix/Run' "$out/mix.log" | tr '\n' ';')"
# Mix.Red calls the reduced-arity forms of lenA and pick in full (pick's drops parameters between kept ones and takes a
# scalar): taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Red useLen usePick 2>&1)
taken Mix.Red && [[ $uses == *"useLen: #[lenA._redArg,"* && $uses == *"usePick: #[pick._redArg]"* ]]
row mix-redarg $(( $? == 0 )) "Mix.Red $(state Mix.Red), calling ${uses//$'\n'/; }"
# Mix.Io calls a function in IO and emptyA's reduced-arity form of a single void parameter, passing ◾ for each: taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Io useReport emptyCount 2>&1)
taken Mix.Io && [[ $uses == *"useReport: #[Nat.add, report]"* && $uses == *"emptyA._redArg]"* ]]
row mix-io $(( $? == 0 )) "Mix.Io $(state Mix.Io), calling ${uses//$'\n'/; }"
# Mix.ModB, a module importing the module Mix.ModA at the exported level (whose IR its view holds as bodiless externs),
# calls boxMap._redArg, whose kept parameters leap's own IR of Mix.ModA shows: taken.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.ModB useBox 2>&1)
taken Mix.ModB && [[ $uses == *"useBox: #[boxMap._redArg"* ]]
row mix-module $(( $? == 0 )) "Mix.ModB $(state Mix.ModB), calling ${uses//$'\n'/; }"
# Mix.Lens's closure of lenA is a partial application of its reduced-arity form's boxed form: taken, and run by Mix.Run.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Lens lenFns 2>&1)
taken Mix.Lens && [[ $uses == *"lenFns: #[lenA._redArg._boxed]"* ]]
row mix-closure $(( $? == 0 )) "Mix.Lens $(state Mix.Lens), calling ${uses//$'\n'/; }"
refused_for Mix.Spec "leap's compiler made in Mix.A"
row mix-specialised $(( $? == 0 )) "Mix.Spec $(state Mix.Spec)"
taken Mix.Q && taken Mix.R
row mix-chain $(( $? == 0 )) "Mix.Q $(state Mix.Q); Mix.R $(state Mix.R)"
# Mix.Hyg calls the reduced-arity form of Mix.A's definition of a hygienic name, which is stock's, and holds a closure
# of its boxed form: taken, and run by Mix.Run.
uses=$(cd "$w/mix-base" && "$TC/lake" env "$TC/lean" --run IrUses.lean Mix.Hyg useHyg hygFns 2>&1)
taken Mix.Hyg && [[ $uses == *"useHyg: #[hygLen._redArg._@.Mix.A."*"._hyg."* && $uses == *"hygFns: #[hygLen._redArg."*"_@"*".Mix.A."*"._boxed]"* ]] \
  && grep -q 'info: Mix/Run.lean:.*hyg 7 \[4\]' "$out/mix.log"
row mix-hygienic $(( $? == 0 )) "Mix.Hyg $(state Mix.Hyg), calling ${uses//$'\n'/; }; $(grep -h 'info: Mix/Run.lean:.*hyg' "$out/mix.log")"
# Mix.HygExt calls Mix.A's hygienic `@[extern]` hygAdd: equal to stock's, but its compiled code is the attribute's:
# refused.
refused_for Mix.HygExt "an \`@[extern]\` definition"
row mix-hygienic-extern $(( $? == 0 )) "Mix.HygExt $(state Mix.HygExt)"
# Stock's ackA.match_1 read as another definition (LEAP_TEST_STOCK_AUX_OTHER): Mix.Q, which mentions it, is refused;
# Mix.R, which mentions Mix.Q's qf.match_1, is taken over the Mix.Q leap built.
cp -r "$w/mix-base" "$w/mix-other"
HOME_NAME=mix-other build mix-other-a "$w/mix-other" --no-olean Mix.A
LEAP_TEST_STOCK_AUX_OTHER=ackA.match_1 HOME_NAME=mix-other build mix-other "$w/mix-other"
q=$(refused mix-other Mix.Q); r=$(grep -h '"module":"Mix.R"' "$w/mix-other"/.lake/leap/build/status.jsonl)
[[ $q == *"it mentions ackA.match_1, an auxiliary definition of Mix.A, which leap built: stock's is another"* && $r == *'"olean":true'* ]]
row mix-aux-other $(( $? == 0 )) "Mix.Q: ${q#*not used: }; Mix.R: ${r:0:80}"
rm -rf "$w/mix-other" "$w/home-mix-other"

# Calls the fixture cannot write (LEAP_TEST_IR_USE adds one to each converted module's compiled code): of a function no
# import defines, and of Mix.A's theorem scale_zero, which has no compiled code. Mix.Pos is refused for each.
for use in Mix.nowhere scale_zero; do
  cp -r "$w/mix-base" "$w/mix-$use"
  HOME_NAME=mix-$use build "mix-$use-a" "$w/mix-$use" --no-olean Mix.A
  LEAP_TEST_IR_USE=$use HOME_NAME=mix-$use build "mix-$use" "$w/mix-$use"
  grep -h "Mix.Pos: its stock .olean is not used" "$w/mix-$use"/.lake/leap/*.log 2>/dev/null | head -1 > "$out/mix-$use.why"
  rm -rf "$w/mix-$use" "$w/home-mix-$use"
done
# Stock's build of Mix.A without the compiled code of a function (LEAP_TEST_STOCK_IR_DROP): scale, which Mix.Pos calls,
# and lenA, the wrapper of the lenA._redArg Mix.Red calls; and Mix.A's stock .olean damaged after Lake's build, which
# Lake still offers Mix.Pos over and the rule does not read. Each refuses its importer.
cases=("scale Mix.Pos" "lenA Mix.Red" "damaged Mix.Pos")
for i in 0 1 2; do
  read -r drop caller <<< "${cases[$i]}"
  cp -r "$w/mix-base" "$w/mix-head-$i"
  HOME_NAME=mix-head-$i build "mix-head-$i-a" "$w/mix-head-$i" --no-olean Mix.A
  if [ "$drop" = damaged ]; then
    python3 -c "import sys; p=sys.argv[1]; b=bytearray(open(p,'rb').read()); b[200]^=0xff; open(p,'wb').write(b)" "$w/mix-head-$i/.lake/build/lib/lean/Mix/A.olean"
    HOME_NAME=mix-head-$i build "mix-head-$i" "$w/mix-head-$i"
  else
    LEAP_TEST_STOCK_IR_DROP=$drop HOME_NAME=mix-head-$i build "mix-head-$i" "$w/mix-head-$i"
  fi
  grep -h "$caller: its stock .olean is not used" "$w/mix-head-$i"/.lake/leap/*.log 2>/dev/null | head -1 > "$out/mix-head-$i.why"
  rm -rf "$w/mix-head-$i" "$w/home-mix-head-$i"
done
grep -q "calls Mix.nowhere, which none of its imports defines" "$out/mix-Mix.nowhere.why" \
  && grep -q "calls scale_zero, of which leap's build of Mix.A has no compiled code" "$out/mix-scale_zero.why" \
  && grep -q "calls scale, which leap's build of Mix.A compiles to (@& tobj, @& tobj) → tobj, stock's to none" "$out/mix-head-0.why" \
  && grep -q "calls lenA._redArg, whose declaration leap's build of Mix.A compiles to (◾, @& tobj) → tobj via (1), stock's to none" "$out/mix-head-1.why" \
  && grep -q "of Mix.A, whose stock build is not read: .*Mix/A.olean: its hash" "$out/mix-head-2.why"
row mix-undefined $(( $? == 0 )) "$(cat "$out"/mix-Mix.nowhere.why "$out"/mix-scale_zero.why "$out"/mix-head-*.why | sed 's/.*not used: //' | tr '\n' ';')"

# A second build of the mix project, with the same cache: nothing is built or converted again.
HOME_NAME=mix build mix-again "$w/mix"; again=$?
[ $again = 0 ] && ! grep -q "Built Mix\|Converted Mix" "$out/mix-again.log"
row mix-again $(( $? == 0 )) "exit $again; $(grep -c 'Built Mix\|Converted Mix' "$out/mix-again.log") modules built or converted again"

# The mixing rule over an import of the dependency set that leap built: dep/top's modules over dep/base's Base, a path
# dependency, which leap builds alone first. Top.Ok, which calls Base's declaration, and Top.Red, which calls
# lenB._redArg, convert; Top.Run is edited, so that leap builds it and runs their converted code.
cp -r bench/gate/stock-olean/dep "$w/dep-base"
(cd "$w/dep-base/top" && "$TC/lake" build) > "$out/dep-lake.log" 2>&1 || { row dep-set 0 "lake build of the dep project failed"; exit 1; }
cp -r "$w/dep-base" "$w/dep"
echo '-- an edit' >> "$w/dep/top/Top/Run.lean"
HOME_NAME=dep build dep-base "$w/dep/top" --no-olean Base; a=$?
HOME_NAME=dep build dep "$w/dep/top"; code=$?
drow() { cat "$w/dep/top"/.lake/leap/*/status.jsonl 2>/dev/null | grep -h "\"module\":\"$1\""; }
dwhy() { grep -h "$1: its stock .olean is not used" "$w/dep/top"/.lake/leap/*.log 2>/dev/null | head -1; }
uses=$(cd "$w/dep-base/top" && "$TC/lake" env "$TC/lean" --run "$w/mix-base/IrUses.lean" Top.Red useLenB 2>&1)
[ $a = 0 ] && [ $code = 0 ] && [[ $(drow Base) != *'"olean":true'* && $(drow Top.Ok) == *'"olean":true'* && $(drow Top.Red) == *'"olean":true'* ]] \
  && grep -q "info: Top/Run.lean:.*(8, 4)" "$out/dep.log" \
  && [[ $uses == *"useLenB: #[lenB._redArg,"* ]]
row dep-set $(( $? == 0 )) "exit $a, $code; Base $([[ $(drow Base) == *'"olean":true'* ]] && echo converted || echo leap-built); Top.Ok $([[ $(drow Top.Ok) == *'"olean":true'* ]] && echo converted || echo built); Top.Red $([[ $(drow Top.Red) == *'"olean":true'* ]] && echo converted || echo "built: $(dwhy Top.Red | sed 's/.*not used: //' | cut -c1-120)"), calling $uses"

# `--no-olean` over the conversions the cache kept: every module built by leap, none taken from the cache.
HOME_NAME=convert build no-olean "$w/convert" --no-olean; code=$?
n=$(converted "$w/convert"); cached=$(cat "$w/convert"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"cached":true')
[ $code = 0 ] && [ "$n" = 0 ] && [ "$cached" = 0 ] && [ "$(rows "$w/convert")" -ge 3 ]
row no-olean $(( $? == 0 )) "exit $code, $n converted, $cached from the cache"
rm -rf "$w/convert" "$w/home-convert"

case_refused() {
  local name=$1 want=$2
  build "$name" "$w/$name"; local code=$?
  local why; why=$(refused "$name" Tiny.A)
  [ $code = 0 ] && [[ $why == *"$want"* ]] && grep -q '"module":"Tiny.A","status":"built"' "$w/$name"/.lake/leap/build/status.jsonl
  row "$name" $(( $? == 0 )) "exit $code; ${why:-Tiny.A not refused}"
  rm -rf "$w/$name" "$w/home-$name"
}
cp -r "$w/base" "$w/overwritten"
python3 -c "import sys; p=sys.argv[1]; b=bytearray(open(p,'rb').read()); b[200]^=0xff; open(p,'wb').write(b)" "$w/overwritten/$A.olean"
case_refused overwritten "its build recorded"
cp -r "$w/base" "$w/truncated"
truncate -s 4096 "$w/truncated/$A.olean"
case_refused truncated "its build recorded"
cp -r "$w/base" "$w/foreign"
python3 - "$w/foreign/$A" <<'PY'
import json, sys
M, MASK = 0xc6a4a7935bd1e995, (1 << 64) - 1
def murmur(key, seed=11):
    h = (seed ^ (len(key) * M)) & MASK
    for i in range(len(key) // 8):
        k = (int.from_bytes(key[i * 8:i * 8 + 8], 'little') * M) & MASK
        k ^= k >> 47
        h = ((h ^ ((k * M) & MASK)) * M) & MASK
    tail, rem = key[len(key) // 8 * 8:], len(key) & 7
    for j in range(rem - 1, -1, -1): h ^= tail[j] << (8 * j)
    if rem: h = (h * M) & MASK
    h ^= h >> 47; h = (h * M) & MASK; h ^= h >> 47
    return h
def lake_hash(b):
    k = (murmur(b) * M) & MASK; k ^= k >> 47; k ^= M
    return format(((1723 ^ k) * M) & MASK, '016x')
base = sys.argv[1]
b = bytearray(open(base + '.olean', 'rb').read())
b[40:80] = b'0123456789abcdef0123456789abcdef01234567'
open(base + '.olean', 'wb').write(b)
old, new = open(base + '.olean.hash').read().strip(), lake_hash(bytes(b))
open(base + '.olean.hash', 'w').write(new)
trace = json.load(open(base + '.trace'))
outputs = trace['outputs']
outputs['o'] = [new + '.olean' if o == old + '.olean' else o for o in outputs['o']] if isinstance(outputs['o'], list) else new + '.olean'
json.dump(trace, open(base + '.trace', 'w'))
PY
case_refused foreign "written by the Lean build"

for phase in read decode records install; do
  cp -r "$w/base" "$w/fault-$phase"
  LEAP_TEST_OLEAN_FAULT=$phase build "fault-$phase" "$w/fault-$phase"; code=$?
  n=$(converted "$w/fault-$phase"); all=$(rows "$w/fault-$phase")
  why=$(refused "fault-$phase" Tiny.A)
  [ $code = 0 ] && [ "$n" = 0 ] && [ "$all" -ge 3 ] && [[ $why == *SIGABRT* ]]
  row "fault-$phase" $(( $? == 0 )) "exit $code, $n converted of $all rows; ${why:-no reason given}"
  rm -rf "$w/fault-$phase" "$w/home-fault-$phase"
done

cp -al "$S/ml-check" "$w/mathlib" 2>/dev/null || { rm -rf "$w/mathlib"; cp -r "$S/ml-check" "$w/mathlib"; }
rm -rf "$w/mathlib/.lake/leap"
build mathlib "$w/mathlib" Mathlib.Logic.Equiv.Array Mathlib.Computability.TuringMachine.ToPartrec; code=$?
n=$(converted "$w/mathlib"); all=$(rows "$w/mathlib")
# Over a toolchain set of this revision's Lean core (its core key, leapmeta-key.py core) leap's build names every
# declaration as stock's and every module converts. A set of an earlier core may name toolchain declarations apart
# (its recorded renames): the modules that call them, and those over the modules leap then built, are refused with
# that reason, and at least 870 convert.
grep -h "its stock .olean is not used" "$w/mathlib"/.lake/leap/*.log > "$out/mathlib-refused.txt" 2>/dev/null
nrefused=$(grep -h "its stock .olean is not used" "$w/mathlib"/.lake/leap/*.log 2>/dev/null | cut -d: -f1 | sort -u | wc -l)
renamed=$(grep -h "names apart" "$w/mathlib"/.lake/leap/*.log 2>/dev/null | wc -l)
if [ "$(cat "$set/core-key" 2>/dev/null)" = "$(python3 -B bench/remote/leapmeta-key.py core HEAD)" ]; then
  [ $code = 0 ] && [ "$n" = "$all" ]
else
  [ $code = 0 ] && [ "$n" -ge 870 ] && [ $(( n + nrefused )) = "$all" ]
fi
row mathlib $(( $? == 0 )) "exit $code, $n of $all converted, $nrefused refused with a reason ($renamed for names leap's toolchain renames)"
rm -rf "$w/mathlib" "$w/home-mathlib"

# LSP end-to-end on a `lake build`-only workspace: open Tiny/B.lean via `leap serve` and wait for fileProgress.
lsp_open() {
  local name=$1 dir=$2 mode=$3 home=$w/home-${HOME_NAME:-$1}
  mkdir -p "$home/.cache/leap/toolchains"
  ln -sfn "$set" "$home/.cache/leap/toolchains/$LEAN_ELAN"
  HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 PATH="$TC:$PATH" \
    python3 - "$BIN" "$dir" "$mode" > "$out/$name.log" 2>&1 <<'PY'
import json, os, pathlib, select, subprocess, sys, time

bin_path, ws_dir, mode = sys.argv[1], pathlib.Path(sys.argv[2]).resolve(), sys.argv[3]
b_path = ws_dir / "Tiny" / "B.lean"
b_uri = b_path.as_uri()
b_text = b_path.read_text()

proc = subprocess.Popen(
    ["bash", "-c", 'exec -a leap "$0" serve', bin_path],
    cwd=str(ws_dir),
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    bufsize=0,
)

def send(msg):
    body = json.dumps(msg).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    proc.stdin.flush()

rx_buf = bytearray()

def recv(deadline):
    while True:
        sep = rx_buf.find(b"\r\n\r\n")
        if sep != -1:
            headers = {}
            for line in rx_buf[:sep].decode("ascii", "replace").split("\r\n"):
                k, _, v = line.partition(":")
                headers[k.strip().lower()] = v.strip()
            n = int(headers.get("content-length", "0"))
            end = sep + 4 + n
            if len(rx_buf) >= end:
                body = bytes(rx_buf[sep + 4:end])
                del rx_buf[:end]
                return json.loads(body.decode("utf-8"))
        rem = deadline - time.time()
        if rem <= 0 or not select.select([proc.stdout], [], [], rem)[0]:
            return None
        chunk = os.read(proc.stdout.fileno(), 65536)
        if not chunk:
            return None
        rx_buf.extend(chunk)

send({
    "jsonrpc": "2.0", "id": 1, "method": "initialize",
    "params": {"processId": None, "rootUri": ws_dir.as_uri(), "capabilities": {}},
})
deadline = time.time() + 180
init_ok = False
while time.time() < deadline:
    msg = recv(deadline)
    if msg is None:
        break
    if msg.get("id") == 1:
        init_ok = "result" in msg
        break
assert init_ok, "initialize failed"
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
open_params = {
    "textDocument": {"uri": b_uri, "languageId": "lean4", "version": 1, "text": b_text},
}
if mode != "default":
    open_params["dependencyBuildMode"] = mode
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": open_params})

diags = None
saw_progress = False
saw_empty_progress = False
done = False
while time.time() < deadline:
    msg = recv(deadline)
    if msg is None:
        break
    m = msg.get("method")
    if m == "textDocument/publishDiagnostics" and msg["params"].get("uri") == b_uri:
        diags = msg["params"].get("diagnostics", [])
        if saw_empty_progress:
            done = True
            break
    elif m == "$/lean/fileProgress" and msg["params"].get("textDocument", {}).get("uri") == b_uri:
        proc_list = msg["params"].get("processing", [])
        if any(p.get("kind", 1) == 1 for p in proc_list):
            saw_progress = True
            saw_empty_progress = False
        else:
            saw_empty_progress = True
            if saw_progress or diags is not None or any(p.get("kind") == 2 for p in proc_list):
                done = True
                break

send({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
send({"jsonrpc": "2.0", "method": "exit", "params": None})
try:
    proc.wait(timeout=10)
except subprocess.TimeoutExpired:
    proc.kill()
errs = [d for d in (diags or []) if d.get("severity", 1) == 1]
if not done:
    sys.stderr.write(proc.stderr.read().decode("utf-8", "replace")[-2000:])
print(json.dumps({"done": done, "errors": len(errs), "firstError": errs[0]["message"] if errs else None}))
sys.exit(0 if done else 1)
PY
}

# lsp-never: fresh `lake build`-only workspace converts Tiny.A from stock .olean without from-source elaboration;
# when Tiny.A.lean is edited (stale .olean), dependencyBuildMode=never refuses to elaborate Tiny.A from source.
cp -r "$w/base" "$w/lsp-never"
lsp_open lsp-never "$w/lsp-never" never; code=$?
n=$(converted "$w/lsp-never")
errs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-never.log" 2>/dev/null || echo 99)
rm -rf "$w/lsp-never" "$w/home-lsp-never"
cp -r "$w/base" "$w/lsp-never-stale"
printf '\ndef extraStale : Nat := 7\n' >> "$w/lsp-never-stale/Tiny/A.lean"
lsp_open lsp-never-stale "$w/lsp-never-stale" never; scode=$?
serrs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-never-stale.log" 2>/dev/null || echo 0)
stale_built=$(cat "$w/lsp-never-stale"/.lake/leap/*/status.jsonl 2>/dev/null | grep -c '"module":"Tiny.A","status":"built"' || true)
stale_built=${stale_built:-0}
[ $code = 0 ] && [ "$errs" = 0 ] && [ "$n" -ge 1 ] && [ $scode = 0 ] && [ "$serrs" -ge 1 ] && [ "$stale_built" = 0 ]
row lsp-never $(( $? == 0 )) "exit $code, errors $errs, $n converted; stale exit $scode, errors $serrs, built $stale_built"
rm -rf "$w/lsp-never-stale" "$w/home-lsp-never-stale"

# lsp-always: fresh `lake build`-only workspace converts Tiny.A from stock .olean, and a second open reuses it.
cp -r "$w/base" "$w/lsp-always"
lsp_open lsp-always "$w/lsp-always" always; code=$?
n=$(converted "$w/lsp-always")
errs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-always.log" 2>/dev/null || echo 99)
t0=$(stat -c %Y "$w/lsp-always/.lake/leap/build/status.jsonl" 2>/dev/null || echo 0)
HOME_NAME=lsp-always lsp_open lsp-always-again "$w/lsp-always" always; acode=$?
t1=$(stat -c %Y "$w/lsp-always/.lake/leap/build/status.jsonl" 2>/dev/null || echo 1)
aerrs=$(python3 -c 'import json,sys; d=json.loads(open(sys.argv[1]).read().splitlines()[-1]); print(d["errors"])' "$out/lsp-always-again.log" 2>/dev/null || echo 99)
[ $code = 0 ] && [ "$errs" = 0 ] && [ "$n" -ge 1 ] && [ $acode = 0 ] && [ "$aerrs" = 0 ] && [ "$t0" = "$t1" ]
row lsp-always $(( $? == 0 )) "exit $code, errors $errs, $n converted; reopen exit $acode, errors $aerrs, mtime $t0==$t1"
rm -rf "$w/lsp-always" "$w/home-lsp-always"
