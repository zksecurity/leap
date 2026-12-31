#!/usr/bin/env bash
# succinct-regress.sh LEAP OUT: `leap succinct` on succinct-regress/demo, with LEAP the `leap` command of an installation that
# has leap-claim-verifier beside leap-elab, and vlean with Mathlib's proof in ~/.cache/leap/succinct, in the new directory OUT.
# It proves, so it needs Linux with systemd and 10 GB of available memory, and takes some minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
leap=$(realpath -s "$1")
mkdir "$2"
out=$(realpath "$2")
cp -r "$here/succinct-regress/demo" "$out/demo"
cp "$here"/claims-regress/demo/Demo/several*.vclaim "$out/demo/Demo/"
# A home of its own, where vlean is a script that passes everything on, tells of it in calls, and can be told to go wrong.
real=$HOME; export HOME=$out/home
mkdir -p "$HOME/.cache/leap/succinct"
for entry in "$real"/.elan "$real"/.cache/leap/*; do [ "${entry##*/}" = succinct ] || ln -s "$entry" "$HOME/${entry#"$real"/}"; done
tools=$(cd "$real"/.cache/leap/succinct/v4.37.0 && pwd -P)
mkdir "$HOME/.cache/leap/succinct/v4.37.0"
ln -s "$tools/Mathlib.vlean" "$HOME/.cache/leap/succinct/v4.37.0/"
[ ! -d "$tools/cache" ] || ln -s "$tools/cache" "$HOME/.cache/leap/succinct/v4.37.0/"
cat > "$HOME/.cache/leap/succinct/v4.37.0/vlean" <<SH
#!/bin/bash
echo "\$*" >> "$out/calls"
case "\$WRONG \$2" in
  "aggregate aggregate") echo "told to fail" >&2; exit 1 ;;
  "version plan") echo "recording batch starting at 7: reserved kernel name at another address for constant 7" >&2; exit 1 ;;
  "stale hash") echo '{"address":"$(sed -n 's/.*"k":"opening".*"address":"\([0-9a-f]*\)".*/\1/p' "$here/claims-regress/demo/Demo/double_even.vclaim")"}'; exit 0 ;;
  "stale open") while [ "\$1" != -o ]; do shift; done; cp "$here/claims-regress/demo/Demo/double_even.vclaim" "\$2"; exit 0 ;;
  "touch plan") echo "-- changed" >> "$out/demo/Demo/Use.lean" ;;
  "relink open") ln -sfn B "$out/demo/link" ;;
  "meddle open") mkdir -p proofs; echo other > "$out/demo/proofs/meddle.vclaim" ;;
esac
exec "$tools/vlean" "\$@"
SH
chmod +x "$HOME/.cache/leap/succinct/v4.37.0/vlean"
export WRONG=
cd "$out/demo"
fail() { echo "FAILED: $*" >&2; exit 1; }
# has REPORT EXPRESSION: whether the Python expression holds of the JSON report `r`.
has() { python3 -c "import json, sys; r = json.load(open(sys.argv[1])); sys.exit(not ($2))" "$1" || { cat "$1" >&2; fail "$2"; }; }
# refused CODE ARGUMENTS...: the command is refused for this reason, and leaves no claim.
refused() {
  local code=$1; shift
  if "$leap" succinct "$@" --json > "$out/refused.json" 2> "$out/refused.log"; then fail "accepted: $*"; fi
  has "$out/refused.json" "r['error']['code'] == '$code'"
  echo "refused, $code: $*"
}
prove() { "$leap" succinct prove "$@" --json > "$out/report.json" 2> "$out/prove.log" || { cat "$out/prove.log" "$out/report.json" >&2; fail "prove $*"; }; }
apply() { python3 "$here/succinct-regress/apply.py" "$out/report.json"; }
build() { "$leap" build --no-cache > "$out/build.log" 2>&1 || { cat "$out/build.log" >&2; fail "the build"; }; }
names="[t['name'] for t in r['theorems']]"

# A claim in .lake is not kept. That holds for a link that leads there before anything is there, too.
ln -s .lake/succinct/unfinished link; ln -s link/deeper deeper
for path in .lake/no.vclaim link/no.vclaim deeper/no.vclaim missing/../link/no.vclaim; do
  if "$leap" succinct prove --theorem twinpriv -o $path 2> "$out/refused.log"; then fail "a claim in .lake: $path"; else [ $? = 2 ] || fail "a claim in .lake: $path"; fi
  grep -q "which is not kept" "$out/refused.log" || fail "the message about $path"
done
[ ! -e .lake/succinct ] || fail "a refused command left something behind"
rm link deeper

refused selection prove --theorem Demo.double_evn -o no.vclaim
has "$out/refused.json" "'Demo.double_even' in r['error']['message']"
refused selection prove --theorem Demo.double -o no.vclaim
refused selection prove --theorem Demo.double_even --module Demo.Notation -o no.vclaim
refused selection prove --theorem Demo.double_even --exclude Demo.Use -o no.vclaim
refused selection prove --module Demo.Evn -o no.vclaim
refused selection prove --module Demo.Even --exclude Demo.em_used -o no.vclaim
refused axiom prove --module Demo.Bad -o no.vclaim
for path in 'Bad.unfinished_step -> sorryAx' 'Bad.by_own -> Bad.own' 'Bad.by_own_choice -> Bad.«Classical.choice»'; do
  has "$out/refused.json" "'$path' in r['error']['message']"
done
# Theorems of one private name, which the names of their modules tell apart.
refused selection prove --theorem twinpriv -o no.vclaim
has "$out/refused.json" "r['error']['names'] == ['_private.Demo.Priv1.0.twinpriv', '_private.Demo.Priv2.0.twinpriv']"
refused notProved open --theorem Demo.double_even -o no.vclaim
[ ! -e no.vclaim ] || fail "a refused command left a claim"

# What Lean can use without naming it, or what a file outside of the targets names, is not called unused.
prove --theorem goal -o no.vclaim --dry-run
has "$out/report.json" "r['possiblyUnused'] == [] and r['theorems'][0]['axioms'] is None"

# A source that changes during a dry run.
WRONG=touch refused changed prove --theorem use_double -o no.vclaim --dry-run
cp "$here/succinct-regress/demo/Demo/Use.lean" Demo/

# A definition that vlean has built in as another version of Lean has it.
WRONG=version refused leanVersion prove --theorem use_double -o no.vclaim

# A build does not see an import after `#lang`.
printf '#lang lean4\ntheorem lang : True := trivial\n' > Demo/Lang.lean
for more in "" --dry-run; do refused selection prove --theorem lang -o no.vclaim $more; done
has "$out/refused.json" "'Remove the line' in r['error']['message']"
rm Demo/Lang.lean

# What is deleted and replaced is in the project's .lake, and only what leap put there.
mkdir "$out/mine"; echo mine > "$out/mine/export.ndjson"; mv .lake/succinct/unfinished "$out/unfinished"; ln -s "$out/mine" .lake/succinct/unfinished
refused state prove --theorem Demo.double_even -o no.vclaim --dry-run
rm .lake/succinct/unfinished; mv "$out/unfinished" .lake/succinct/unfinished; echo mine > .lake/succinct/unfinished/notes
[ "$(cat "$out/mine/export.ndjson")" = mine ] || fail "a file elsewhere was changed"

# Line endings of two bytes, and a path that needs escapes.
printf '/- é -/\r\n\r\n/-! Lines. -/\r\n\r\ntheorem crlf : 1 + 1 = 2 :=\r\n  rfl\r\n' > Demo/Crlf.lean
prove --theorem crlf -o 'proofs/a"b\c.vclaim' --dry-run
python3 - "$out/report.json" <<'PY' || fail "the bytes of an edit"
import json, sys
text = open("Demo/Crlf.lean", "rb").read()
edit = next(e for e in json.load(open(sys.argv[1]))["edits"] if e["theorem"])
sys.exit(text[edit["start"]:edit["end"]] != b":=\r\n  rfl" or edit["replacement"] != ':= by\r\n  vlean_verify "../proofs/a\\"b\\\\c.vclaim"')
PY
echo "line endings and escapes: as they should be"

# Every form of a proof. The dry run says the same as the run, which is what is applied.
prove --module Demo.Forms -o proofs/forms.vclaim --dry-run
cp "$out/report.json" "$out/dry.json"
[ ! -e proofs ] || fail "a dry run wrote a claim"
has "$out/dry.json" "{t['name']: t['status'] for t in r['theorems']} == {**{'Forms.' + n: 'edit' for n in ['by_equations', 'with_where', 'by_lemma', 'é_and_α', 'with_variable', 'hidden', 'A.B', '«A.B»']}, **{'Forms.' + n: 'byHand' for n in ['in_mutual', 'also_in_mutual', 'one_fact', 'other_fact', 'twin_a', 'twin_b']}}"
prove --module Demo.Forms -o proofs/forms.vclaim
python3 - "$out/dry.json" "$out/report.json" <<'PY' || fail "the dry run says something else"
import json, sys
dry, wet = (json.load(open(f)) for f in sys.argv[1:])
sys.exit(dry["edits"] != wet["edits"] or dry["declarations"] != wet["declarations"])
PY
apply; build
[ "$(grep -c 'vlean_verify "../proofs/forms.vclaim"' Demo/Forms.lean)" = 8 ] || fail "the edits of Forms.lean"
[ "$(cat .lake/succinct/unfinished/notes)" = mine ] && [ "$(ls .lake/succinct/unfinished)" = notes ] || fail "what is left of unfinished work"
echo "every form of a proof: replaced"

# An excluded theorem is proved all the same when a selected one uses it.
prove --module Demo.Even --exclude Demo.helper --exclude Demo.double_aux --exclude Demo.parity_loop -o no.vclaim --dry-run
has "$out/report.json" "r['notes'] == ['Demo.double_aux is not in the claim, but it is proved too, because Demo.double_even uses it.', 'Demo.helper is not in the claim, but it is proved too, because Demo.double_even uses it.']"

# Two theorems, one of them private. Their helper is not used elsewhere, `double_even` is.
prove --theorem Demo.double_even --theorem Demo.helper -o proofs/even.vclaim
has "$out/report.json" "$names == ['Demo.helper', 'Demo.double_even'] and [h['name'] for h in r['possiblyUnused']] == ['Demo.double_aux']"
has "$out/report.json" "r['claim']['axioms'] == ['propext', 'Quot.sound'] or set(r['claim']['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'}"
apply; build
cp proofs/even.vclaim "$out/even.vclaim"
refused wouldLoseTheorems prove --theorem Demo.parity_loop -o proofs/even.vclaim
cmp proofs/even.vclaim "$out/even.vclaim"
echo "two related theorems: replaced"

# Another theorem on top, after everything but the claims is gone. The earlier theorems are in the claim again.
rm -rf .lake
prove --theorem use_double --theorem Demo.double_even --theorem Demo.helper -o proofs/even.vclaim
has "$out/report.json" "[t['status'] for t in r['theorems']] == ['alreadyClaimed', 'alreadyClaimed', 'edit'] and r['declarations']['new'] == 2"
apply; build
echo "from the claims alone: proved on top"

# A lost claim, whose absence breaks the build.
rm proofs/even.vclaim
if "$leap" build --no-cache > "$out/build.log" 2>&1; then fail "a build without its claim"; fi
refused build prove --module Demo.Use -o proofs/use.vclaim
"$leap" succinct open --theorem use_double --theorem Demo.double_even --theorem Demo.helper -o proofs/even.vclaim > "$out/open.log" 2>&1 || { cat "$out/open.log" >&2; fail "open"; }
build
echo "a lost claim: restored"

# `leap clean` keeps the proofs.
"$leap" clean
[ -d .lake/succinct/proofs ] && [ ! -e .lake/leap/set ] || fail "leap clean"
# Another statement needs another proof.
sed -i 's/^def double (n : Nat) : Nat := n + n/def double (n : Nat) : Nat := 2 * n/' Demo/Even.lean
if "$leap" build --no-cache > "$out/build.log" 2>&1; then fail "a claim of another statement"; fi
grep -q "proves a different statement" "$out/build.log" || fail "the message about another statement"
cp "$here/succinct-regress/demo/Demo/Even.lean" "$here/succinct-regress/demo/Demo/Use.lean" Demo/
sed -i 's/^def double (n : Nat) : Nat := n + n/def double (n : Nat) : Nat := 2 * n/' Demo/Even.lean
prove --theorem use_double --theorem Demo.double_even --theorem Demo.helper -o proofs/even.vclaim
apply; build
rm -f proofs/use.vclaim
"$leap" succinct open --theorem use_double -o proofs/use.vclaim > "$out/open.log" 2>&1
grep -q "2 statements were proved under the name use_double" "$out/open.log" || { cat "$out/open.log" >&2; fail "open of a name with two statements"; }
echo "another statement: proved again"

# The first statement again, which is proved already: `open` gives the claim of the one selected last, not of the one that has
# the latest proof.
cp "$here/succinct-regress/demo/Demo/Even.lean" "$here/succinct-regress/demo/Demo/Use.lean" Demo/
prove --theorem use_double --theorem Demo.double_even --theorem Demo.helper -o proofs/even.vclaim
has "$out/report.json" "r['declarations']['earlier'] >= 3"
apply; build
rm proofs/even.vclaim
"$leap" succinct open --theorem use_double --theorem Demo.double_even --theorem Demo.helper -o proofs/even.vclaim > "$out/open.log" 2>&1 || { cat "$out/open.log" >&2; fail "open"; }
build
echo "an earlier statement: opened again"

# A run that stops after it has taken in claims goes on where it was. The claims have theorems in common.
rm -rf .lake/succinct "$out/calls"
if WRONG=aggregate "$leap" succinct prove --theorem on_both -o proofs/both.vclaim > "$out/prove.log" 2>&1; then fail "a proof without its last step"; fi
# The work goes on from the library, and would be other work with another one.
root=$(head -c 400 "$tools/Mathlib.vlean" | sed -n '1s/.*"after":"\([0-9a-f]\{12\}\).*/\1/p')
ls .lake/succinct/unfinished | grep -q "^$root-" || fail "the library in the name of the work"
work() { grep -- "--json prove" "$out/calls" | sed 's/.*--work-dir \([^ ]*\).*/\1/' | sort -u; }
[ "$(grep -c -- "--json attach" "$out/calls")" = 1 ] && [ "$(work | wc -l)" = 1 ] || { cat "$out/calls" "$out/prove.log" >&2; fail "claims with theorems in common"; }
[ -d "$(work)" ] || fail "the work of an unfinished run is gone"
# A dry run of something else, with a claim that is new to the project, leaves the work and the finished proofs alone.
before=$(work); sed '/^theorem B/,$d' Demo/Several.lean > Demo/OnA.lean; sed -i 's/theorem A/theorem fromA/' Demo/OnA.lean
echo 'theorem on_one : True := fromA' >> Demo/OnA.lean
prove --theorem on_one -o no.vclaim --dry-run
[ -d "$before" ] && [ -z "$(ls .lake/succinct/proofs)" ] || fail "a dry run changed the project's proofs"
rm Demo/OnA.lean
attached=$(grep -c -- "--json attach" "$out/calls")
# What a build without vlean leaves behind is not what `leap succinct` reads.
"$leap" build --no-vlean +Demo.Priv1 > "$out/build.log" 2>&1 || { cat "$out/build.log" >&2; fail "a build without vlean"; }
prove --theorem on_both -o proofs/both.vclaim
[ "$(grep -c -- "--json attach" "$out/calls")" = "$attached" ] && [ "$(work | wc -l)" = 1 ] || { cat "$out/calls" >&2; fail "going on with an unfinished run"; }
apply; build
echo "an unfinished run: went on"

# Two private theorems of one name are two theorems for a claim's file and for `open`.
one=_private.Demo.Priv1.0.twinpriv two=_private.Demo.Priv2.0.twinpriv
prove --module Demo.Priv1 --module Demo.Priv2 -o proofs/priv.vclaim
cp proofs/priv.vclaim "$out/priv.vclaim"
has "$out/report.json" "r['claim']['theorems'] == ['$one', 'uses_priv1', '$two', 'uses_priv2']"
refused wouldLoseTheorems prove --theorem $one --theorem uses_priv1 --theorem uses_priv2 -o proofs/priv.vclaim
has "$out/refused.json" "r['error']['names'] == ['$two']"
refused selection open --theorem twinpriv -o no.vclaim
rm proofs/priv.vclaim
"$leap" succinct open --theorem $one --theorem uses_priv1 --theorem $two --theorem uses_priv2 -o proofs/priv.vclaim > "$out/open.log" 2>&1 || { cat "$out/open.log" >&2; fail "open of private theorems"; }
cmp proofs/priv.vclaim "$out/priv.vclaim" || fail "the claim of private theorems is another one"
echo "private theorems of one name: told apart"

# Nothing is written that leap's kernel does not take, nor over a file that somebody else has written meanwhile.
printf 'theorem double_even : True := trivial\n' > Demo/Stale.lean
WRONG=stale refused prover prove --theorem double_even -o proofs/stale.vclaim
grep -q "leap's kernel does not take" "$out/refused.json" || { cat "$out/refused.json" >&2; fail "a claim of another statement"; }
[ ! -e proofs/stale.vclaim ] || fail "a claim of another statement was written"
WRONG=meddle refused output prove --theorem em_used -o proofs/meddle.vclaim
[ "$(cat proofs/meddle.vclaim)" = other ] || fail "a file of somebody else was replaced"

# Nor somewhere else than the path leads to now, when a link in it has changed meanwhile.
mkdir A B; ln -s A link; cp proofs/priv.vclaim A/em.vclaim
WRONG=relink refused output prove --theorem em_used --module Demo.Priv1 --module Demo.Priv2 -o link/em.vclaim
cmp A/em.vclaim proofs/priv.vclaim && [ -z "$(ls B)" ] || fail "a claim was written where its path does not lead"
rm -r A B link

# Proofs go on from each other, so none may be missing.
mv .lake/succinct/proofs/0001.vlean "$out/first.vlean"
refused state prove --theorem em_used -o proofs/em.vclaim
mv "$out/first.vlean" .lake/succinct/proofs/0001.vlean
prove --theorem em_used -o proofs/em.vclaim
echo "a missing proof: noticed"
