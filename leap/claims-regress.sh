#!/usr/bin/env bash
# claims-regress.sh LEAP OUT: vlean claims as proofs, with LEAP the `leap` command of an installation that has
# leap-claim-verifier beside leap-elab, in the new directory OUT.
# - claims-regress/demo: files with claims that hold and claims that fail in every way. Their messages are compared with
#   claims-regress/expected.txt, and what an editor shows with claims-regress/editor.txt (REBASE=1 writes both).
# - claims-regress/chain: a claim's module is built again when a body that its imports do not expose changes, or its claim
#   does, and only then; what `leap export` writes for the theorems; and `--no-vlean`.
# - claims-regress/swap: what is cached of a module is of the claim that was checked, and of the checkout's own.
# - a project in two checkouts, and an update of leap while it runs.
# - claims-regress/checker.py: `leanchecker` on theorems that a claim proves, in projects that have them twice.
# - claims-regress/first.py: the first use of the module VLean in new projects, with an empty cache.
# - claims-regress/off.py: what `--no-vlean` refuses, whatever is built or cached.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
leap=$(realpath -s "$1")
mkdir "$2"
out=$(realpath "$2")
cp -r "$here/claims-regress/demo" "$here/claims-regress/chain" "$here/claims-regress/swap" "$here/lean-vlean" "$out/"
# The projects have no word about where the module VLean comes from: leap brings it along.
claim=$out/double_even.vclaim
mv "$out/demo/Demo/double_even.vclaim" "$claim"

# The files a claim can be mistaken for, or turn into.
cd "$out/demo/Demo"
cp "$claim" .
python3 - <<'PY'
import os
claim = open('double_even.vclaim').read()
at = claim.index('"data":"') + 200000
open('changed.vclaim', 'w').write(claim[:at] + ('A' if claim[at] != 'A' else 'B') + claim[at + 1:])
open('cut.vclaim', 'w').write(claim[:300000])
open('version.vclaim', 'w').write(claim.replace('"hash_version":6', '"hash_version":7', 1))
open('format.vclaim', 'w').write(claim.replace('"version":2', '"version":1', 1).replace('"name":"double_even",', '', 1))
for name in 'publication.vlean', 'publication.vclaim': open(name, 'w').write(claim.replace('"kind":"claim"', '"kind":"publication"', 1))
os.mkdir('folder.vclaim')
open('pointer.vclaim', 'w').write('version https://git-lfs.github.com/spec/v1\noid sha256:4d7a\nsize 446405\n')
open('text.vclaim', 'w').write('hello\n')
PY
cd "$out"
"$leap" -d demo build --no-cache > demo.log 2>&1 && { echo "demo: the files with bad claims built" >&2; exit 1; }
# Each file's messages, in the files' order.
python3 - demo.log > messages.txt <<'PY'
import re, sys
files, at = {}, None
for line in open(sys.argv[1]):
    if m := re.match(r'(?:error|warning|info): (Demo/\w+\.lean):', line): at = m[1]
    elif re.match(r'[✔⚠✖ℹ] |trace: |Some required|Saving|\d+ modules', line): at = None
    if at: files.setdefault(at, []).append(line)
for f in sorted(files): print(f'== {f}\n' + ''.join(files[f]).rstrip())
PY
[ -z "${REBASE:-}" ] || cp messages.txt "$here/claims-regress/expected.txt"
diff -u "$here/claims-regress/expected.txt" messages.txt
echo "messages: as expected"
# One that says nothing is not among them.
"$leap" -d demo build --no-cache Demo.{Good,Tactic,Intro,Sync,Sections,Renamed,Ordinary,Messages,Macro,Several} > good.log 2>&1 ||
  { cat good.log; echo "demo: a file with good claims did not build" >&2; exit 1; }
echo "good claims: built"
python3 "$here/claims-regress/editor.py" "$leap" demo > editor.txt
[ -z "${REBASE:-}" ] || cp editor.txt "$here/claims-regress/editor.txt"
diff -u "$here/claims-regress/editor.txt" editor.txt
echo "in an editor: as expected"

A=chain/Chain/A.lean; C=chain/Chain/double_even.vclaim
body() { sed -i "s/^public def double.*/public def double (n : Nat) : Nat := $1/" $A; }
# step NAME ok|fail built|cached [built|cached]: whether the build succeeds, and whether it elaborates the modules C, F and G,
# which have the claim by `succinct theorem`, under another name, and by hand with metadata, and the modules H and I (as those
# before, if it does not say), which build when leap-kernel refuses their certificates, for the statement and for the form. E, which has it by hand from bytes that no later build can be held against, is
# elaborated in every build. E and G leave their certificates to be checked while the module goes on.
step() {
  local result=ok module modules=
  "$leap" -d chain build --no-cache > chain.log 2>&1 || result=fail
  for module in C F G H I E; do
    if grep -qE "(Built|Building) Chain\.$module " chain.log; then modules+=" built"; else modules+=" cached"; fi
  done
  [ "$result$modules" = "$2 $3 $3 $3 ${4:-$3} ${4:-$3} built" ] || { cat chain.log; echo "$1: $result,$modules; expected $2, $3" >&2; exit 1; }
  echo "$1: $result,$modules"
}
# Modules of this run alone: leap's cache has those of earlier ones.
run="-- $(cat /proc/sys/kernel/random/uuid)"
for module in C E F G H I; do echo "$run" >> chain/Chain/$module.lean; done
cp "$claim" $C; step "first build" ok built; step "unchanged" ok cached
axioms="'use' depends on axioms: [propext, Quot.sound, VLean.sound]"
grep -qF "$axioms" chain.log || { cat chain.log; echo "the axioms of a cached module" >&2; exit 1; }
echo "$run" >> chain/Chain/D.lean; step "an importer changed" ok cached
grep -qF "$axioms" chain.log || { cat chain.log; echo "the axioms through a cached import" >&2; exit 1; }
# The theorem that a claim proves, one that uses it, and the same for a theorem that the claim has under another name.
# An export has only what the build set has, from which a build leaves out what it takes for an import's interface alone.
LEAP_EXACT_SET=1 "$leap" -d chain build > exact.log 2>&1
"$leap" -d chain export Chain.D -- use > export.ndjson
"$leap" -d chain export Chain.F -- use_moved > moved.ndjson
"$leap" -d chain export Chain.G -- noted > noted.ndjson
python3 - export.ndjson moved.ndjson noted.ndjson <<'PY'
import json, sys
def read(path):
    names, order, theorems = {0: ''}, [], {}
    text = open(path).read()
    terms = {}
    for line in map(json.loads, text.splitlines()):
        for kind, part in (('str', 'str'), ('num', 'i')):
            if kind in line and 'in' in line: names[line['in']] = f"{names[line[kind]['pre']]}.{line[kind][part]}".lstrip('.')
        if 'const' in line: terms[line['ie']] = names[line['const']['name']]
        for kind in ('axiom', 'thm'):
            if kind in line:
                order.append(names[line[kind]['name']])
                if kind == 'thm': theorems[order[-1]] = line[kind]
    before = order[:order.index('double_even')]
    assert {'propext', 'Classical.choice', 'Quot.sound'} <= set(before), f'{path}: the axioms: {before}'
    assert 'value' not in theorems['double_even'], f'{path}: a proof of the theorem of the claim'
    assert 'VLean' not in text and 'vlean' not in text, f'{path}: the certificate'
    return theorems, terms, order
theorems, _, order = read(sys.argv[1])
assert 'value' in theorems['use'] and order[-1] == 'use', order[-3:]
theorems, terms, order = read(sys.argv[2])
assert order[-3:] == ['double_even', 'Moved.even', 'use_moved'], order[-3:]
assert terms[theorems['Moved.even']['value']] == 'double_even', 'the proof of the renamed theorem'
assert theorems['Moved.even']['type'] == theorems['double_even']['type'], 'its statement'
theorems, terms, order = read(sys.argv[3])
assert order[-2:] == ['double_even', 'noted'] and terms[theorems['noted']['value']] == 'double_even', order[-2:]
PY
LEAP_EXACT_SET=1 "$leap" -d demo build Demo.Ordinary > exact.log 2>&1
"$leap" -d demo export Demo.Ordinary -- from_evidence > evidence.ndjson
grep '^{"thm"' evidence.ndjson | tail -n 1 | grep -q '"value"' || { echo "the export of a theorem that no claim proves" >&2; exit 1; }
echo "exports: as expected"
body '2 * n'; step "hidden body changed" fail built; step "again" fail built cached; step "and again" fail built cached
body 'n + n'; step "hidden body restored" ok cached
body '2 * n'; step "changed once more" fail built cached
body 'n + n'; echo '-- a comment' >> $A; step "restored with a comment" ok cached
echo '-- a comment' >> chain/Chain/B.lean; step "a comment in between" ok cached
cp demo/Demo/changed.vclaim $C; step "invalid claim" fail built
rm $C; step "no claim" fail built
cp "$claim" $C; step "claim restored" ok cached

# With vlean off, what builds with it on: over the same cache, whose entries are as good afterwards as before.
off() {
  local result=ok
  "$leap" -d "$2" --no-vlean "${@:4}" > off.log 2>&1 || result=fail
  [ "$result" = "$3" ] || { cat off.log; echo "$1 without vlean: $result; expected $3" >&2; exit 1; }
  # leap refuses what imports its own VLean, and what is cached of another. The axiom itself, when it is built, is refused by its kernel.
  # `env lean` builds nothing, and does not find what was built with vlean on.
  [ "$result" = ok ] || grep -qE 'imports `VLean`|takes only what was built with `--no-vlean`|declares the axiom `VLean.sound`|VLean.sound is disabled' off.log || { cat off.log; echo "$1 without vlean: the message" >&2; exit 1; }
  echo "$1 without vlean: $result"
}
off "a cached module with a claim" chain fail build --no-cache Chain.C
off "one that uses it" chain fail build --no-cache Chain.D
mkdir plain; cp -r chain/lean-toolchain chain/Chain plain/; rm plain/Chain/[C-I].lean
printf 'name = "plain"\ndefaultTargets = ["Chain"]\n\n[[lean_lib]]\nname = "Chain"\nglobs = ["Chain.+"]\n' > plain/lakefile.toml
"$leap" -d plain build --no-cache > plain.log 2>&1 || { cat plain.log; exit 1; }
off "a cached project with no claim" plain ok build --no-cache
off "a module without a claim beside one with it" chain ok build --no-cache Chain.B2
off "all of the project" chain fail build --no-cache
step "with vlean again" ok cached
echo 'import Chain.C
#eval 1' > chain/Loose.lean
# A project that has a module VLean of its own, which comes before the one that leap brings along.
mkdir -p own/Demo; cp -r lean-vlean/VLean lean-vlean/VLean.lean demo/lean-toolchain own/
cp demo/Demo/Good.lean "$claim" own/Demo/; cp demo/Demo/Good.lean own/Loose.lean; cp "$claim" own/
printf 'name = "own"\ndefaultTargets = ["Demo"]\n\n[[lean_lib]]\nname = "VLean"\n\n[[lean_lib]]\nname = "Demo"\nglobs = ["Demo.+"]\n' > own/lakefile.toml
for file in {demo,own}\ {lean,env\ lean}\ Demo/Good.lean {chain,own}\ {lean,env\ lean}\ Loose.lean; do
  "$leap" -d $file > lean.log 2>&1 || { cat lean.log; echo "$file" >&2; exit 1; }
  "$leap" -d $file > lean.log 2>&1 || { cat lean.log; echo "$file, again" >&2; exit 1; }
  off "$file:" "${file%% *}" fail ${file#* }
done
! "$leap" -d chain --no-vlean export Chain.D -- use > off.ndjson 2> off.log && [ ! -s off.ndjson ] && grep -q "an export checks nothing" off.log ||
  { cat off.log; echo "an export without vlean" >&2; exit 1; }

# A claim's file changes after it was checked and before its module is done: A's by the module itself, B's from outside.
swap() {
  local result=ok
  "$leap" -d swap build --no-cache "Swap.$1" > swap.log 2>&1 || result=fail
  [ "$result" = "$3" ] || { cat swap.log; echo "$2: $result; expected $3" >&2; exit 1; }
  echo "$2: $result"
}
for module in A B; do echo "$run" >> swap/Swap/$module.lean; done
cp "$claim" swap/Swap/swapped.vclaim; swap A "claim replaced while it is used" ok
[ "$(cat swap/Swap/swapped.vclaim)" = "no claim" ] || { echo "the module did not replace its claim" >&2; exit 1; }
swap A "the next build" fail
cp "$claim" swap/Swap/read.vclaim
# Once the module has read the file, which its time of access tells, or after a while.
python3 - swap/Swap/read.vclaim <<'PY' &
import os, sys, time
path = sys.argv[1]
os.utime(path, (0, os.stat(path).st_mtime))
end = time.time() + 60
while os.stat(path).st_atime == 0 and time.time() < end: time.sleep(0.02)
time.sleep(1)
open(path + '.new', 'w').write('no claim')
os.rename(path + '.new', path)
PY
swap B "claim read by hand and replaced" ok
wait
[ "$(cat swap/Swap/read.vclaim)" = "no claim" ] || { echo "the claim was not replaced" >&2; exit 1; }
swap B "the next build" fail

# Two checkouts of one project, over one cache: each has its own claim, which an absolute path would not name.
for checkout in here there; do
  mkdir -p $checkout/P; cp chain/lean-toolchain $checkout/; cp "$claim" $checkout/P/
  printf 'name = "p"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\nglobs = ["P.+"]\n' > $checkout/lakefile.toml
done
# checkout NAME ok|fail built|cached WHAT
checkout() {
  local result=ok module=cached
  "$leap" -d "$1" build --no-cache > checkout.log 2>&1 || result=fail
  ! grep -qE '(Built|Building) P\.C ' checkout.log || module=built
  [ "$result $module" = "$2 $3" ] || { cat checkout.log; echo "$4, $1: $result, $module; expected $2, $3" >&2; exit 1; }
  echo "$4, $1: $result, $module"
}
# from PATH: the module of both, with its claim at PATH.
from() {
  for checkout in here there; do
    printf 'import VLean\ndef double (n : Nat) : Nat := n + n\nsuccinct theorem double_even (n : Nat) : double n %% 2 = 0 from "%s"\n%s\n' "$1" "$run" > $checkout/P/C.lean
  done
}
from double_even.vclaim
checkout here ok built "a claim beside its module"; checkout there ok cached "the same in another checkout"
cp demo/Demo/changed.vclaim there/P/double_even.vclaim
checkout there fail built "its claim changed"; checkout here ok cached "the other's did not"
from "$out/here/P/double_even.vclaim"
for name in here there; do
  checkout $name fail built "an absolute path"
  grep -q 'is absolute' checkout.log || { cat checkout.log; echo "the message for an absolute path" >&2; exit 1; }
done

# An update while leap runs: what runs goes on with the verifier of its own release, and what starts later has the new one's.
mkdir releases
for release in old new; do cp -al "$(realpath "$(dirname "$leap")")" releases/$release; done
rm releases/new/leap-claim-verifier; printf '#!/bin/sh\nexit 1\n' > releases/new/leap-claim-verifier; chmod +x releases/new/leap-claim-verifier
ln -s old releases/current
cat > here/P/C.lean <<LEAN
import VLean
def double (n : Nat) : Nat := n + n
run_meta IO.FS.writeFile "$out/started" ""; while !(← System.FilePath.pathExists "$out/updated") do IO.sleep 20
succinct theorem double_even (n : Nat) : double n % 2 = 0 from "double_even.vclaim"
$run
LEAN
releases/current/leap -d here build --no-cache > update.log 2>&1 & build=$!
while [ ! -e started ] && kill -0 $build; do sleep 0.05; done
ln -sfn new releases/current; touch updated
wait $build || { cat update.log; echo "a build during an update" >&2; exit 1; }
echo "a build during an update: ok"
echo "$run, later" >> here/P/C.lean
! releases/current/leap -d here build --no-cache > update.log 2>&1 && grep -q 'could not verify the claim' update.log ||
  { cat update.log; echo "a build after an update" >&2; exit 1; }
echo "a build after an update: its own verifier"

# The checker, on modules that no leap writes.
python3 "$here/claims-regress/checker.py" "$leap" "$claim" "$out/checker"

# The first use, and an editor that is open during an update.
ln -sfn old releases/current
python3 "$here/claims-regress/first.py" "$leap" "$claim" "$out/releases" "$out/first"

# What is refused without vlean.
python3 "$here/claims-regress/off.py" "$leap" "$claim" "$out/off"
