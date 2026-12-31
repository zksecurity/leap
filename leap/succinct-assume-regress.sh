#!/usr/bin/env bash
# succinct-assume-regress.sh LEAP OUT: `leap succinct prove --assume` and `vlean_verify .. using ..`, with what succinct-regress.sh needs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/succinct-regress/common.sh" "$1" "$2"
says() { has "$out/refused.json" "all(s in r['error']['message'] for s in $1)"; }

# What cannot be a hypothesis is refused before anything is proved, with the way there.
refused assumption prove --theorem Given.uses_neither --assume Given.fact -o no.vclaim; says "['none of the selected theorems uses Given.fact']"
refused assumption prove --theorem Given.fact --assume Given.fact -o no.vclaim; says "['selected and assumed']"
refused assumption prove --theorem Given.uses --assume Given.three -o no.vclaim; says "['Given.three is no theorem']"
refused selection prove --theorem Given.uses --assume Given.fcat -o no.vclaim
refused assumption prove --theorem Given.uses_same --assume Given.same -o no.vclaim; says "['about every universe']"
refused assumption prove --theorem Given.by_definition --assume Given.fact -o no.vclaim; says "['Given.three -> Given.three._proof_1 -> Given.fact', 'no theorem']"
refused assumption prove --theorem Given.about_definition --assume Given.fact -o no.vclaim; says "['the statement of Given.about_definition', 'Given.three -> Given.three._proof_1 -> Given.fact']"
# A verifier without a proof system for zero-knowledge claims.
[ -n "$("$(dirname "$(realpath "$leap")")/leap-claim-verifier" --releases)" ] || { refused setup prove --zk --theorem Given.uses -o no.vclaim; says "['zero-knowledge claims yet']"; }
[ ! -e no.vclaim ] || fail "a refused command left a claim"
echo "what cannot be assumed: refused"

# By way of a theorem at two universes, and with universes of its own. The one that uses no assumed theorem is proved whole.
prove --theorem Given.uses --theorem Given.uses_universe --theorem Given.uses_neither --assume Given.fact --assume Given.sum -o proofs/given.vclaim
has "$out/report.json" "[t['using'] for t in r['theorems']] == [['Given.fact', 'Given.sum'], ['Given.fact'], []]"
has "$out/report.json" "r['claim']['theorems'] == ['Given.uses._given', 'Given.uses_universe._given', 'Given.uses_neither']"
has "$out/report.json" "[u['name'] for u in r['possiblyUnused']] == ['Given.paired']"
python3 - proofs/given.vclaim <<'PY' || fail "the claim names a theorem that it assumes"
import sys
sys.exit(any(name in open(sys.argv[1]).read() for name in ["Given.fact", "Given.sum", "paired"]))
PY
apply; build
printf 'import Demo.Given\n#print axioms Given.uses\n#print axioms Given.fact\n' > Axioms.lean
"$leap" lean Axioms.lean > "$out/axioms.log" 2>&1 || { cat "$out/axioms.log" >&2; fail "the axioms"; }
grep -q "'Given.uses' depends on axioms.*VLean.sound" "$out/axioms.log" && grep -q "'Given.fact' does not depend" "$out/axioms.log" || { cat "$out/axioms.log" >&2; fail "the axioms"; }
# The same again finds its own work, with nothing new to prove or to change. From others, it does not know the original proof.
prove --theorem Given.uses --assume Given.sum --assume Given.fact -o proofs/again.vclaim
has "$out/report.json" "r['claim']['theorems'] == ['Given.uses._given'] and r['declarations']['new'] == 0 and r['edits'] == []"
has "$out/report.json" "[(t['status'], t['using']) for t in r['theorems']] == [('alreadyClaimed', ['Given.fact', 'Given.sum'])]"
refused assumption prove --theorem Given.uses --assume Given.fact -o no.vclaim; says "['the source proves Given.uses by a claim, from Given.fact, Given.sum']"
printf 'theorem taken (n : Nat) : n + 0 = n := Given.fact n\ntheorem taken._given : True := trivial\n' | sed '1i import Demo.Given' > Demo/Taken.lean
refused assumption prove --theorem taken --assume Given.fact -o no.vclaim; says "['a declaration taken._given already']"
rm Demo/Taken.lean
# Names that are others in the namespace of the theorem, and one that is a keyword.
cat > Demo/Shadow.lean <<'LEAN'
theorem rootFact : 1 + 0 = 1 := rfl
theorem «end» : 2 + 0 = 2 := rfl
namespace S
theorem rootFact : True := trivial
theorem «end» : True := trivial
theorem shadowed : 1 + 0 = 1 ∧ 2 + 0 = 2 := ⟨_root_.rootFact, _root_.«end»⟩
end S
LEAN
prove --theorem S.shadowed --assume rootFact --assume «end» -o proofs/shadow.vclaim
apply; build
# In a file that starts with `module`, from a theorem that is private there.
printf 'module\n\npublic section\n\nprivate theorem own_fact : 1 + 0 = 1 := rfl\n\ntheorem in_a_module : 2 + (1 + 0) = 3 := congrArg (2 + \xc2\xb7) own_fact\n' > Demo/InModule.lean
printf 'module\n\npublic import Demo.InModule\n\npublic theorem uses_module : 2 + (1 + 0) = 3 := in_a_module\n' > Demo/OnModule.lean
prove --theorem in_a_module --assume own_fact -o proofs/module.vclaim
apply; build
echo "from assumed theorems: proved"

# The claim stays good when the assumed theorem has another proof, and not when it says something else.
cp Demo/Given.lean "$out/Given.lean"
sed -i 's/^theorem fact .*/theorem fact (n : Nat) : n + 0 = n := by simp/' Demo/Given.lean; build
sed -i 's/^theorem fact .*/theorem fact (n : Nat) : n = n + 0 := rfl/; s/^theorem paired.*/theorem paired.{u} {α : Type u} (x : α) (n : Nat) : (x, n + 0) = (x, n) := rfl/' Demo/Given.lean
wrong() { if "$leap" build --no-cache +Demo.Given > "$out/build.log" 2>&1; then fail "$1"; fi; grep -q "$2" "$out/build.log" || { cat "$out/build.log" >&2; fail "the message about $1"; }; }
wrong "an assumed theorem that says something else" "proves a different statement"
cp "$out/Given.lean" Demo/Given.lean; sed -i 's/ using _root_.Given.fact, _root_.Given.sum/ using Given.sum, Given.fact/' Demo/Given.lean
wrong "assumed theorems in another order" "proves a different statement"
cp "$out/Given.lean" Demo/Given.lean; sed -i 's/ using _root_.Given.fact, _root_.Given.sum//' Demo/Given.lean
wrong "a claim without its assumed theorems" "Given.uses._given"
cp "$out/Given.lean" Demo/Given.lean; sed -i 's/ using _root_.Given.fact, _root_.Given.sum/ using Nat.succ, Given.sum/' Demo/Given.lean
wrong "a definition for an assumed theorem" "does not prove anything"
cp "$out/Given.lean" Demo/Given.lean; build
echo "the assumed theorems: compared"

# The claim again, by the theorem's name.
cp proofs/given.vclaim "$out/given.vclaim"; rm proofs/given.vclaim
"$leap" succinct open --theorem Given.uses --theorem Given.uses_universe --theorem Given.uses_neither -o proofs/given.vclaim > "$out/open.log" 2>&1 || { cat "$out/open.log" >&2; fail "open"; }
build
echo "the claim: opened again"
