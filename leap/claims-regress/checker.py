"""checker.py LEAP CLAIM OUT: what `leanchecker` says of theorems that a claim proves and that other modules of a project have too, or
whose statements mean something else there, in the new directory OUT. leap writes no `.olean` files: stock Lean and checker.lean do.
LEAP is an installation's `leap`, beside its verifier."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here, leap, claim, out = Path(__file__).parent, Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(sys.argv[3])
stock = Path(os.environ.get('ELAN_HOME') or Path.home() / '.elan') / 'toolchains/leanprover--lean4---v4.37.0'
(out / 'VLean').mkdir(parents=True)
out = out.resolve()
env = {**os.environ, 'LEAN_PATH': f'{out}:{stock}/lib/lean'}


def lean(*args): subprocess.run([stock / 'bin/lean', *args], env=env, check=True, cwd=out)


for name, text in {
    'Def': 'def double (n : Nat) : Nat := n + n\n',
    'Truth': 'import Def\ntheorem truth (n : Nat) : double n % 2 = 0 := (congrArg (· % 2) (Nat.two_mul n).symm).trans (Nat.mul_mod_right 2 n)\n',
    'Block': 'inductive Block where | mk\ninductive Nest where | mk : List Nest → Nest\n',
    'VLean/Core': (here.parent / 'lean-vlean/VLean/Core.lean').read_text(),
    'Ordinary': (here / 'demo/Demo/Ordinary.lean').read_text().replace('import VLean\n', 'import VLean.Core\n'),
    'First': 'module\npublic import VLean.Core\npublic axiom T : @VLean.sound = @VLean.sound\n',
    'Second': 'module\nimport First\npublic def dummy := Prop\n',
    'Third': 'module\nimport Second\npublic import VLean.Core\npublic theorem T : @VLean.sound = @VLean.sound := Eq.refl @VLean.sound\n',
    'Other': 'module\npublic axiom T : True\n',
    'Between': 'module\nimport Other\npublic theorem by_axiom : True := T\n',
    'Lone': 'module\nimport Between\npublic theorem T : True := True.intro\n',
}.items():
    (out / f'{name}.lean').write_text(text)
    lean(f'{name}.lean', '-o', f'{name}.olean')
(out / 'leanchecker').symlink_to(leap)

ITSELF, UNSEEN = "Itself: while replaying declaration 'double_even':\nunknown constant 'double_even'\n", "Using: while replaying declaration 'double_even':\nunknown constant 'lemma'"
AXIOM = 'the vlean certificate of `stated` is refused: its statement rests on the axiom `U`'
OTHER_CLAIM = 'is refused: no opening of the claim has the address'
def again(name, module): return f"environment already contains '{name}' (in module '{module}')"
def over(name, first, second): return f"environment already contains '{name}' (already declared in module '{first}', redeclared in module '{second}')"
# The default mode trusts the proofs of imports, which it omits, and finds no certificate in one of those. It reads both proofs of a
# theorem that it needs and two imports have.
TRUSTED = object()
def twice(theorem, module, name, first, second): return f"Cannot check '{theorem}' in {module}: both {first} and {second} declare '{name}', and"
# Modules, in this order and others, and what is wrong with them: a part of the message, or two for `--fresh`, which gets a root that
# imports them unless there is only one, and for the default mode, which gets them all.
CASES = {
    'a claim': ([['Cert']], None),
    'with a proof beside it': ([['Cert', 'Valid'], ['Valid', 'Cert']], None),
    'both used by a module with neither': ([['UseBoth']], None),
    'with a proof by itself beside it': ([['Cert', 'Itself'], ['Itself', 'Cert']], ITSELF),
    'with a proof by what is not imported beside it': ([['Lemma', 'Cert', 'Using'], ['Using', 'Cert', 'Lemma'], ['Cert', 'Lemma', 'Using']], UNSEEN),
    'over a proof': ([['CertOver']], twice('double_even', 'CertOver', 'double_even', 'Valid', 'CertOver')),
    'below a proof that is checked alone': ([['ValidOver']], (twice('double_even', 'ValidOver', 'double_even', 'Cert', 'ValidOver'), TRUSTED)),
    'below a proof': ([['Cert', 'ValidOver'], ['ValidOver', 'Cert']], twice('double_even', 'ValidOver', 'double_even', 'Cert', 'ValidOver')),
    'below a proof by a lemma of the claim, alone': ([['ByLemma']], (twice('double_even', 'ByLemma', 'double_even', 'Cert', 'ByLemma'), TRUSTED)),
    'below a proof by a lemma of the claim': ([['Cert', 'ByLemma'], ['ByLemma', 'Cert']], twice('double_even', 'ByLemma', 'double_even', 'Cert', 'ByLemma')),
    'beside a proof by a lemma of another proof': ([['ByOther', 'Cert'], ['Cert', 'ByOther']], twice('double_even', 'ByOther', 'double_even', 'Valid', 'ByOther')),
    'an axiom in its statement': ([['Stated']], AXIOM),
    'an axiom in its statement that another module proves': ([['Stated', 'Proves'], ['Proves', 'Stated']], AXIOM),
    'an axiom in its statement that is a theorem of another import': ([['StatedOverBoth']], OTHER_CLAIM),
    # In one module, without imports.
    'alone': ([['Flat']], None),
    'a recursor that is an unsafe axiom': ([['FlatUnsafeRec']], "unknown constant 'Nat.rec'"),
    'a quotient without its induction': ([['FlatNoInd']], "without the 'Quot.ind' that belongs to it"),
    'a quotient with an unsafe constructor': ([['FlatUnsafeMk']], "'Quot.mk'"),
    'a quotient without its constructor': ([['FlatNoMk']], "'Quot.mk'"),
    'a quotient without its lift': ([['FlatNoLift']], "without the 'Quot.lift' that belongs to it"),
    'the same recursor twice': ([['FlatTwoRec']], "FlatTwoRec declares 'True.rec' twice"),
    'the same constant of the quotient twice': ([['FlatTwoInd']], "FlatTwoInd declares 'Quot.ind' twice"),
    'an axiom in place of a constructor of lists': ([['FlatOwnNil']], None),
    'that axiom twice': ([['FlatOwnNilTwice']], again('List.nil', 'FlatOwnNilTwice')),
    'that axiom twice in an import': ([['OverSupport']], again('List.nil', 'SupportNilTwice')),
    'a definition in place of a constructor of lists': ([['FlatNilByTheorem']], None),
    'that definition by an axiom that is a theorem too': ([['FlatNilByAxiomFirst']], again('ReviewU', 'FlatNilByAxiomFirst')),
    'that definition by a theorem that is an axiom too': ([['FlatNilByTheoremFirst']], again('ReviewU', 'FlatNilByTheoremFirst')),
    'another such axiom twice': ([['FlatOwnConsTwice']], again('List.cons', 'FlatOwnConsTwice')),
    'a definition twice that only the kernel looks up': ([['FlatTwoEager']], again('eagerReduce', 'FlatTwoEager')),
    'a recursor of another type': ([['FlatOtherRec']], 'Invalid recursor Nat.rec'),
    'a nested type, which the claim says nothing of': ([['Nested']], 'the vlean certificate of `nested` is refused'),
    'a nested type without a recursor of its own': ([['NestedNoRec']], "unknown constant 'Nest.rec_1'"),
    'a recursor that another module declares': ([['BesideRec']], over('Nat.rec', 'Init.Prelude', 'SecondRec')),
    # `Other` has the axiom that `Lone` proves below its import. That is refused over the module's own imports, whatever the claim.
    'an ordinary theorem that an import has as an axiom': ([['Cert', 'Lone'], ['Lone', 'Cert']], over('T', 'Other', 'Lone')),
    'a type that two modules have between them': ([['OverBlock']], "missing constructor 'Block.mk'"),
}
# Without claims, as leap is without them, also where `VLean` is imported.
PLAIN = {
    'two proofs': ([['Valid', 'Again'], ['Again', 'Valid'], ['VLean.Core', 'Valid', 'Again']], None),
    'a proof by itself beside another': ([['Valid', 'Itself'], ['Itself', 'Valid']], "unknown constant 'double_even'"),
    'alone, by a proof': ([['Plain']], None),
    # Theorems about the axiom behind claims are no certificates.
    'theorems about the axiom': ([['Ordinary']], None),
    'one that an import has as an axiom, for itself': ([['Third']], over('T', 'First', 'Third')),
    'an ordinary theorem that an import has as an axiom, without a claim': ([['Lone']], over('T', 'Other', 'Lone')),
}
# The default mode splits a run over 16 modules or more among several checkers, by the files' sizes in the order of the names. A module
# with a claim is larger than all of the others here together, and has a checker of its own.
PADS = [f'Pad{k}' for k in range(16)]
SPLIT = {
    'a claim, and its use by another checker': (['Cert', 'UseCert'], None),
    'the use alone': (['UseCert'], TRUSTED),
    'a claim that is refused, and its use by another checker': (['Stated', 'UseStated'], AXIOM),
    'a claim of another statement': (['Nested'], OTHER_CLAIM),
    'a claim, and a proof over it by another checker': (['Cert', 'ValidOver'], twice('double_even', 'ValidOver', 'double_even', 'Cert', 'ValidOver')),
    'two claims, of which one is refused': (['Cert', 'Stated'], AXIOM),
    'no claim': (['Valid', 'Again'], TRUSTED),
}


def check_split(case):
    what, (modules, wrong) = case
    done = subprocess.run([out / 'leanchecker', *modules, *PADS], env={**env, 'LEAN_NUM_THREADS': '4', 'LEAP_CHECKER_TIMING': '1'}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    size = lambda m: (out / f'{m}.olean').stat().st_size
    claims = [m for m in modules if m in ('Cert', 'Stated', 'Nested')]
    rest = sum(size(m) for m in [*modules, *PADS] if m not in claims)
    accepted, found = done.returncode == 0, done.stdout.count('Found a vlean certificate')
    # What a split run tells at its end, if it doesn't start again because of a claim.
    ok = found == 1 and all(size(m) > rest for m in claims) if claims else found == 0 and 'mode=sharded' in done.stdout
    ok = ok and (accepted if wrong is None or wrong is TRUSTED else not accepted and wrong in done.stdout)
    said = '' if ok else f': exit {done.returncode}, expected {wrong}\n{done.stdout}'
    return f"split, {what}: {'accepted' if accepted else 'refused'}{said}", ok


def check(case):
    what, k, imports, wrong, claims, fresh = case
    if isinstance(wrong, tuple): wrong = wrong[0 if fresh else 1]
    done = subprocess.run([out / 'leanchecker', *(['--fresh', imports[0] if len(imports) == 1 else f'Root{k}'] if fresh else imports)], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    accepted = done.returncode == 0
    if wrong is None or wrong is TRUSTED: ok = accepted and ('Found a vlean certificate' in done.stdout) == (claims and wrong is None)
    else: ok = not accepted and wrong in done.stdout
    said = '' if ok else f': exit {done.returncode}, expected {wrong}\n{done.stdout}'
    return f"{what}, {' '.join(imports)}{', fresh' if fresh else ''}: {'accepted' if accepted else 'refused'}{said}", ok


# With claims, the default mode checks the same modules in the same way.
cases = [(what, imports, wrong, claims, fresh) for of, claims in ((CASES, True), (PLAIN, False)) for what, (orders, wrong) in of.items() for imports in orders for fresh in ([True, False] if claims else [True])]
# The modules, and a root for each case.
lean('--run', here / 'checker.lean', claim, out, *(' '.join(imports) for _, imports, *_ in cases))
with ThreadPoolExecutor(4) as pool: results = [*pool.map(check, [(what, k, *rest) for k, (what, *rest) in enumerate(cases)]), *pool.map(check_split, SPLIT.items())]
for said, _ in results: print(said)
sys.exit(not all(ok for _, ok in results))
