#!/usr/bin/env bash
# succinct-zk-regress.sh LEAP OUT: `leap succinct prove --zk`, with what succinct-regress.sh needs, where vlean and leap-claim-verifier are
# built with their feature clear-release: the proofs are checked like others, and hide nothing. Alice publishes theorems, and Bob, who has no
# more than that, builds on them.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/succinct-regress/common.sh" "$1" "$2"
verifier=$(dirname "$(realpath "$leap")")/leap-claim-verifier
[ "$("$verifier" --releases)" = 0 ] || fail "$verifier is not built for this test"
nodes() { grep -c '^{"k":"node"' "$1"; }
cp -r "$here/succinct-zk-regress/alice" "$out/work"; mkdir "$out/public"; cp -r "$here/succinct-zk-regress/bob" "$out/public/bob"

# Alice proves two theorems with one claim. It permits all standard axioms for both, and says nothing about the lemma.
cd "$out/work"
prove --zk --theorem Alice.even --theorem Alice.decided -o Alice/alice.vclaim
has "$out/report.json" "r['claim']['theorems'] == ['Alice.even', 'Alice.decided'] and r['claim']['cites'] == [] and len(r['claim']['axioms']) == 3"
has "$out/report.json" "[len(t['axioms']) for t in r['theorems']] == [3, 3] and [u['name'] for u in r['possiblyUnused']] == ['Alice.hidden_lemma']"
has "$out/report.json" "any('hide nothing' in n for n in r['notes'])"
[ "$(nodes Alice/alice.vclaim)" = 1 ] && ! grep -q hidden_lemma Alice/alice.vclaim || fail "Alice's claim"
apply; sed -i '/hidden_lemma/d' Alice/Even.lean; build
# The same theorems again are another file, with nothing new to prove.
prove --zk --theorem Alice.even --theorem Alice.decided -o Alice/again.vclaim --dry-run
# A lost claim is made again, and never becomes one that shows more.
refused sealed open --theorem Alice.even -o Alice/again.vclaim
refused sealed open --theorem Alice.even --theorem Alice.decided -o Alice/alice.vclaim
"$leap" succinct open --zk --theorem Alice.even --theorem Alice.decided -o Alice/alice.vclaim > "$out/open.log" 2>&1 || { cat "$out/open.log" >&2; fail "open"; }
[ "$(nodes Alice/alice.vclaim)" = 1 ] || fail "the claim opened again"
build
mkdir "$out/public/alice"; cp -r Alice lakefile.toml lean-toolchain "$out/public/alice/"
echo "Alice: published"

# Bob builds on them, by claims that have Alice's in them.
cd "$out/public/bob"
refused sealed prove --theorem Bob.first -o Bob/no.vclaim; has "$out/refused.json" "'Alice.even' in r['error']['message'] and '--zk' in r['error']['message']"
prove --zk --theorem Bob.first -o Bob/first.vclaim
has "$out/report.json" "r['claim']['theorems'] == ['Bob.first'] and r['claim']['cites'] == ['Alice.even', 'Alice.decided']"
[ "$(nodes Bob/first.vclaim)" = 2 ] || fail "the claims in Bob's first"
python3 - ../alice/Alice/alice.vclaim Bob/first.vclaim <<'PY' || fail "Alice's proof is not in Bob's claim as she wrote it"
import sys
alice, bob = (open(p).read().split('\n', 1)[1] for p in sys.argv[1:]); sys.exit(not bob.startswith(alice))
PY
apply; build
refused notProved open --zk --theorem Bob.first -o Bob/again.vclaim
prove --zk --theorem Bob.second -o Bob/second.vclaim; apply; build
# One that rests on no other sealed claim stays among the project's proofs, and an ordinary claim is taken into the proof itself.
prove --theorem Bob.plain -o Bob/plain.vclaim; apply; build
finished=$(ls .lake/succinct/proofs)
rm -rf .lake/succinct
prove --zk --theorem Bob.both -o Bob/both.vclaim
has "$out/report.json" "r['claim']['theorems'] == ['Bob.both'] and sorted(r['claim']['cites']) == ['Alice.decided', 'Alice.even', 'Bob.first', 'Bob.second']"
[ "$(nodes Bob/both.vclaim)" = 4 ] || fail "Alice's claim is not there once"
[ -n "$finished" ] && [ -z "$(ls .lake/succinct/proofs)" ] || fail "later proofs would go on from one that assumes something"
apply; build
echo "Bob: built on them, also on both sides of a diamond"

# From Alice's theorem for a hypothesis, the claim has nothing of hers.
prove --zk --theorem Bob.given --assume Alice.even -o Bob/given.vclaim
has "$out/report.json" "r['claim']['cites'] == [] and r['theorems'][0]['using'] == ['Alice.even']"
[ "$(nodes Bob/given.vclaim)" = 1 ] && ! grep -q Alice.even Bob/given.vclaim || fail "Alice's theorem in the claim"
apply; build
printf 'import Bob.Main\n#print axioms Bob.both\n#print axioms Bob.given\n' > Axioms.lean
"$leap" lean Axioms.lean > "$out/axioms.log" 2>&1 || { cat "$out/axioms.log" >&2; fail "the axioms"; }
[ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound, VLean.sound\]" "$out/axioms.log")" = 2 ] || { cat "$out/axioms.log" >&2; fail "the axioms"; }
echo "Bob: from a hypothesis"

# Changed files.
python3 "$here/succinct-zk-regress/tamper.py" "$verifier" Bob/both.vclaim
cp Bob/both.vclaim "$out/both.vclaim"
python3 - Bob/both.vclaim <<'PY'
import sys
lines = open(sys.argv[1]).readlines(); at = [i for i, l in enumerate(lines) if l.startswith('{"k":"node"')]
open(sys.argv[1], 'w').writelines(lines[:at[0]] + lines[at[1]:])
PY
if "$leap" build --no-cache > "$out/build.log" 2>&1; then fail "a claim without what it builds on"; fi
grep -q "is damaged or incomplete" "$out/build.log" || { cat "$out/build.log" >&2; fail "the message about a claim without what it builds on"; }
cp "$out/both.vclaim" Bob/both.vclaim; build
echo "changed claims: refused"
