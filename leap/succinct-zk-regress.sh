#!/usr/bin/env bash
# succinct-zk-regress.sh LEAP OUT VERIFIER: `leap succinct prove --zk`, with what succinct-regress.sh needs, where vlean and
# leap-claim-verifier are built with their feature clear-release, whose proofs are checked like others and hide nothing, or both with
# draft-release, for vlean's proof system. VERIFIER is a leap-claim-verifier without either, as a release has it. Alice publishes theorems, and Bob, who has no
# more than that, builds on them.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/succinct-regress/common.sh" "$1" "$2"
verifier=$(dirname "$(realpath "$leap")")/leap-claim-verifier
# Whether claims show what they build on.
case $("$verifier" --releases) in 0) says='hide nothing'; shows=1 ;; "1 2") says='is not reviewed'; shows= ;; *) fail "$verifier is not built for this test" ;; esac
[ -z "$("$3" --releases)" ] || fail "$3 is built for this test"
# The same leap with that verifier.
mkdir "$out/released"; cp "$(realpath "$leap")" "$out/released/leap-elab"; ln -s leap-elab "$out/released/leap"; cp "$3" "$out/released/leap-claim-verifier"
ln -s "$(dirname "$(realpath "$leap")")/native" "$out/released/native"; released=$out/released/leap
nodes() { grep -c '^{"k":"node"' "$1"; }
# built CLAIM NODES CITED ON: the last claim, CLAIM, has NODES proofs in it and theorems CITED if claims show what they build on, and otherwise
# one proof and none. The report says for both that it builds on the theorems ON. Both are lists of Python.
built() {
  local n=$2 cited=$3; [ -n "$shows" ] || { n=1; cited='[]'; }
  has "$out/report.json" "sorted(r['claim']['cites']) == $cited and sorted(r['claim']['buildsOn']) == $4"
  [ "$(nodes "$1")" = "$n" ] || fail "$(nodes "$1") proofs in $1"
}
cp -r "$here/succinct-zk-regress/alice" "$out/work"; mkdir "$out/public"; cp -r "$here/succinct-zk-regress/bob" "$out/public/bob"

# Alice proves two theorems with one claim. It permits all standard axioms for both, and says nothing about the lemma.
cd "$out/work"
# A source that changes at the end: the proofs are kept, and hidden, although the run is not recorded.
cp Alice/Even.lean "$out/Even.lean"
WRONG=late refused changed prove --zk --theorem Alice.even --theorem Alice.decided -o Alice/alice.vclaim
[ -e .lake/succinct/proofs/0001.vlean ] && [ ! -e .lake/succinct/runs/0001.json ] || fail "the test of an interrupted run"
cp "$out/Even.lean" Alice/Even.lean
refused sealed prove --theorem Alice.even -o Alice/alice.vclaim
refused sealed open --theorem Alice.even -o Alice/alice.vclaim
prove --zk --theorem Alice.even --theorem Alice.decided -o Alice/alice.vclaim
has "$out/report.json" "r['claim']['theorems'] == ['Alice.even', 'Alice.decided'] and r['claim']['cites'] == [] and len(r['claim']['axioms']) == 3"
has "$out/report.json" "[len(t['axioms']) for t in r['theorems']] == [3, 3] and [u['name'] for u in r['possiblyUnused']] == ['Alice.hidden_lemma']"
has "$out/report.json" "any('$says' in n for n in r['notes']) and not any('had proofs before' in n for n in r['notes'])"
[ "$(nodes Alice/alice.vclaim)" = 1 ] && ! grep -q hidden_lemma Alice/alice.vclaim || fail "Alice's claim"
apply; sed -i '/hidden_lemma/d' Alice/Even.lean; build
# No later build takes what this one makes of the claim: a leap that takes no such proofs refuses it before and after, in the same project,
# also where another module imports it. The two are one leap to the cache.
printf 'import Alice.Even\ntheorem Alice.down : Alice.double 1 %% 2 = 0 := Alice.even 1\n' > Alice/Down.lean
unreleased() {
  for command in "build" "build +Alice.Down" "lean Alice/Down.lean"; do
    if "$released" $command > "$out/build.log" 2>&1; then cat "$out/build.log" >&2; fail "$1: leap $command takes a claim of a proof system that is not released"; fi
    grep -q "is for another version of vlean" "$out/build.log" || { cat "$out/build.log" >&2; fail "$1: the message of leap $command"; }
  done
}
unreleased "before"
for _ in 1 2; do "$leap" build > "$out/build.log" 2>&1 && grep -q "Built Alice.Even" "$out/build.log" || { cat "$out/build.log" >&2; fail "a result that is kept"; }; done
"$leap" lean Alice/Down.lean > "$out/build.log" 2>&1 || { cat "$out/build.log" >&2; fail "a file on top of the claim"; }
unreleased "after"
rm Alice/Down.lean
# More theorems than one claim can have.
{ echo 'namespace Many'; for i in $(seq 65); do echo "theorem t$i : $i = $i := rfl"; done; echo 'end Many'; } > Alice/Many.lean
refused selection prove --zk --module Alice.Many -o Alice/many.vclaim --dry-run; has "$out/refused.json" "'at most 64' in r['error']['message']"
rm Alice/Many.lean
# The same theorems again are another file, with nothing new to prove.
prove --zk --theorem Alice.even --theorem Alice.decided -o Alice/again.vclaim --dry-run
# A lost claim is made again, and never becomes one that shows more.
refused sealed open --theorem Alice.even -o Alice/again.vclaim
refused sealed open --theorem Alice.even --theorem Alice.decided -o Alice/alice.vclaim
# Nor does an ordinary claim come from this project, which has the proofs with the lemma: it would have a hash of them.
refused sealed prove --theorem Alice.even -o Alice/ordinary.vclaim
printf 'theorem Alice.unrelated : 1 = 1 := rfl\n' > Alice/Other.lean
refused sealed prove --theorem Alice.unrelated -o Alice/ordinary.vclaim; has "$out/refused.json" "'hash of all' in r['error']['message']"
rm Alice/Other.lean; [ ! -e Alice/ordinary.vclaim ] || fail "a refused command left a claim"
"$leap" succinct open --zk --theorem Alice.even --theorem Alice.decided -o Alice/alice.vclaim > "$out/open.log" 2>&1 || { cat "$out/open.log" >&2; fail "open"; }
[ "$(nodes Alice/alice.vclaim)" = 1 ] || fail "the claim opened again"
build
mkdir "$out/public/alice"; cp -r Alice lakefile.toml lean-toolchain "$out/public/alice/"
echo "Alice: published"

# Bob builds on them, by claims that have Alice's in them.
cd "$out/public/bob"
refused sealed prove --theorem Bob.first -o Bob/no.vclaim; has "$out/refused.json" "'Alice.even' in r['error']['message'] and '--zk' in r['error']['message']"
prove --zk --theorem Bob.first -o Bob/first.vclaim
has "$out/report.json" "r['claim']['theorems'] == ['Bob.first']"
built Bob/first.vclaim 2 "['Alice.decided', 'Alice.even']" "['Alice.even']"
[ -z "$shows" ] || python3 - ../alice/Alice/alice.vclaim Bob/first.vclaim <<'PY' || fail "Alice's proof is not in Bob's claim as she wrote it"
import sys
alice, bob = (open(p).read().split('\n', 1)[1] for p in sys.argv[1:]); sys.exit(not bob.startswith(alice))
PY
apply; build
refused notProved open --zk --theorem Bob.first -o Bob/again.vclaim
prove --zk --theorem Bob.second -o Bob/second.vclaim; apply; build
# One that rests on no other sealed claim stays among the project's proofs, and an ordinary claim is taken into the proof itself.
# leap does not take what vlean writes for a zero-knowledge claim if it is an ordinary one, or tells which axioms the proof uses.
WRONG=unsealed refused prover prove --zk --theorem Bob.plain -o Bob/plain.vclaim; has "$out/refused.json" "'no zero-knowledge claim' in r['error']['message']"
WRONG=tight refused prover prove --zk --theorem Bob.plain -o Bob/plain.vclaim; has "$out/refused.json" "'all standard axioms' in r['error']['message']"
[ ! -e Bob/plain.vclaim ] && [ -z "$(find .lake/succinct/proofs .lake/succinct/runs -type f 2> /dev/null)" ] || fail "a wrong claim was taken"
prove --theorem Bob.plain -o Bob/plain.vclaim; apply; build
finished=$(ls .lake/succinct/proofs)
# From a proof that was made for an ordinary claim: that is said, also after a run that ended without a claim, and no ordinary one comes
# after it.
"$leap" succinct open --theorem Bob.plain -o Bob/plain.vclaim > "$out/open.log" 2>&1 || { cat "$out/open.log" >&2; fail "open"; }
WRONG=meddle refused output open --zk --theorem Bob.plain -o Bob/sealed.vclaim
[ "$(cat Bob/sealed.vclaim)" = other ] && [ -e .lake/succinct/proofs/hidden ] || fail "the test of a run without a claim"
rm Bob/sealed.vclaim
for _ in 1 2; do
  "$leap" succinct open --zk --theorem Bob.plain -o Bob/sealed.vclaim > "$out/open.log" 2>&1 || { cat "$out/open.log" >&2; fail "open --zk"; }
  grep -q "had proofs before its first zero-knowledge claim" "$out/open.log" || { cat "$out/open.log" >&2; fail "the note about ordinary claims"; }
done
refused sealed open --theorem Bob.plain -o Bob/plain.vclaim
rm Bob/sealed.vclaim
rm -rf .lake/succinct
prove --zk --theorem Bob.both -o Bob/both.vclaim
has "$out/report.json" "r['claim']['theorems'] == ['Bob.both']"
built Bob/both.vclaim 4 "['Alice.decided', 'Alice.even', 'Bob.first', 'Bob.second']" "['Bob.first', 'Bob.second']"
[ -n "$finished" ] && [ -z "$(ls .lake/succinct/proofs)" ] || fail "later proofs would go on from one that assumes something"
apply; build
prove --zk --theorem Bob.direct -o Bob/direct.vclaim
built Bob/direct.vclaim 3 "['Alice.decided', 'Alice.even', 'Bob.first']" "['Alice.even', 'Bob.first']"
apply; build
echo "Bob: built on them, also on both sides of a diamond, and on one that builds on another"

# From Alice's theorem for a hypothesis, the claim has nothing of hers.
prove --zk --theorem Bob.given --assume Alice.even -o Bob/given.vclaim
has "$out/report.json" "r['theorems'][0]['using'] == ['Alice.even']"
built Bob/given.vclaim 1 "[]" "[]"
! grep -q Alice.even Bob/given.vclaim || fail "Alice's theorem in the claim"
apply; build
printf 'import Bob.Main\n#print axioms Bob.both\n#print axioms Bob.given\n' > Axioms.lean
"$leap" lean Axioms.lean > "$out/axioms.log" 2>&1 || { cat "$out/axioms.log" >&2; fail "the axioms"; }
[ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound, VLean.sound\]" "$out/axioms.log")" = 2 ] || { cat "$out/axioms.log" >&2; fail "the axioms"; }
echo "Bob: from a hypothesis"

# Changed files.
python3 "$here/succinct-zk-regress/tamper.py" "$verifier" Bob/both.vclaim ../alice/Alice/alice.vclaim
# A proof tells nothing by its length, and is another one each time.
[ "$says" = 'hide nothing' ] || python3 - ../alice/Alice/alice.vclaim Bob/{first,second,both,given}.vclaim <<'PY' || fail "proofs that differ in length, or do not differ"
import json, sys
proofs = {json.loads(line)['data'] for path in sys.argv[1:] for line in open(path) if line.startswith('{"k":"proof"')}
sys.exit(len(proofs) != 5 or len({len(p) for p in proofs}) != 1)
PY
cp Bob/both.vclaim "$out/both.vclaim"; sed -i 2d Bob/both.vclaim
if "$leap" build --no-cache > "$out/build.log" 2>&1; then fail "a claim without its second line"; fi
grep -q "is damaged or incomplete" "$out/build.log" || { cat "$out/build.log" >&2; fail "the message about a claim without its second line"; }
cp "$out/both.vclaim" Bob/both.vclaim; build
echo "changed claims: refused"
