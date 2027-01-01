"""python3 -m unittest test_run, in bench/random/: with a stock and a leap that answer each `#synth` with its class, and one of them something else."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

import run

HERE = Path(__file__).resolve().parent

# A stand-in for `lean --json FILE`: WRONG is Python that can change `answers` (line, severity, text), `status` or anything else, with `text` the file's.
LEAN = r'''#!/usr/bin/env python3
import json, os, re, signal, sys, time
text = open(sys.argv[-1]).read()
answers = [(1, 'information', 'Nat : Type')] if text.startswith('#check Nat') else [
    (text[:m.start()].count('\n') + 1, 'information', m[1]) for m in re.finditer(r'^#synth (\w+)', text, re.M)]
status = None
{wrong}
for line, severity, said in answers:
    print(json.dumps(dict(caption='', data=said, pos=dict(line=line, column=0), severity=severity)))
sys.exit(status if status is not None else int(any(s == 'error' for _, s, _ in answers)))
'''


def answer(word: str, by: str, severity: str = 'information') -> str:
    return f"answers = [(n, {severity!r}, {by!r}) if said == {word!r} else (n, s, said) for n, s, said in answers]"


class RunTest(unittest.TestCase):
    def run_with(self, leap: str = '', stock: str = '', accepted: str = '[]', args: tuple[str, ...] = (), native: str = '') -> tuple[subprocess.CompletedProcess[str], list[dict[str, str]]]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            here = root / 'bench/random'
            here.mkdir(parents=True)
            for name in ('run.py', 'instances.py'):
                (here / name).write_text((HERE / name).read_text())
            (here / 'accepted.json').write_text(accepted)
            (root / 'leap/lean-meta').mkdir(parents=True)
            (root / 'leap/lean-meta/lean-toolchain').write_text('leanprover/lean4:v4.0.0\n')
            (root / 'bench/leap-toolchain.sh').write_text(f'echo {root}\n')
            (root / 'leap/native.sh').write_text(native or f'[ "$LEAP_TOOLCHAIN" = {root} ] && touch {root}/library\n')
            # leap answers only with its native library.
            leap = f"if not os.path.exists('{root}/library'): status = 1; answers = []; print('no native library', file=sys.stderr)\n{leap}"
            for file, wrong in (('elan/toolchains/leanprover--lean4---v4.0.0/bin/lean', stock), ('leap/target/release/leap-elab', leap)):
                (root / file).parent.mkdir(parents=True)
                (root / file).write_text(LEAN.format(wrong=wrong))
                (root / file).chmod(0o755)
            done = subprocess.run([sys.executable, '-B', str(here / 'run.py'), str(root / 'out'), '--seed', '1', *(args or ('--files', '2')), '--generator', 'instances'],
                                  env=os.environ | {'ELAN_HOME': str(root / 'elan')}, capture_output=True, text=True)
            found = root / 'out/differences.jsonl'
            return done, [json.loads(line) for line in found.read_text().splitlines()] if found.exists() else []

    def assert_no_comparison(self, said: str, **sides: str) -> None:
        done, found = self.run_with(**sides)
        self.assertNotEqual(done.returncode, 0)
        self.assertIn(said, done.stderr)
        self.assertEqual(found, [])

    def test_equal_outputs_are_no_difference(self) -> None:
        done, found = self.run_with()
        self.assertEqual((done.returncode, found), (0, []), done.stderr)

    def test_errors_of_both_are_no_difference(self) -> None:
        done, found = self.run_with(*[answer('Repr', 'failed to synthesize', 'error')] * 2)
        self.assertEqual((done.returncode, found), (0, []), done.stderr)

    def test_a_difference_is_cut_down_to_its_declaration(self) -> None:
        done, found = self.run_with(answer('Hashable', 'WRONG'))
        self.assertEqual((done.returncode, len(found)), (0, 2), done.stderr)
        for d in found:
            self.assertEqual((d['component'], d['seed'], d['stock'], d['leap']), ('instance search', 1, 'Hashable', 'WRONG'))
            self.assertRegex(d['declaration'], r'\A(set_option .* in\n)?#synth Hashable .*\Z')

    def test_an_error_that_leap_alone_has_shows_in_its_status_too(self) -> None:
        found = self.run_with(answer('Hashable', 'Hashable', 'error'))[1]
        self.assertTrue(found)
        for d in found:
            self.assertEqual((d['stock'].splitlines()[-1], d['leap'].splitlines()[-1]), ('exit status 0', 'exit status 1'))

    def test_a_leap_that_crashes_or_ends_otherwise_differs(self) -> None:
        for wrong, ended in (("if '#synth Repr' in text: print('partial', end='', flush=True); os.kill(os.getpid(), signal.SIGTERM)", 'ended by signal 15'),
                             ("if '#synth Repr' in text: status = 1; print('out of memory', file=sys.stderr)", 'exit status 1\nout of memory'),
                             ("if '#synth Repr' in text: status = 3", 'exit status 3')):
            with self.subTest(ended):
                found = self.run_with(wrong)[1]
                self.assertTrue(found)
                self.assertTrue(all(ended in d['leap'] and '#synth Repr' in d['declaration'] for d in found), found)

    def test_a_stock_that_crashes_or_fails_without_an_error_is_no_comparison(self) -> None:
        crash = "if '#synth' in text: print('partial', end='', flush=True); os.kill(os.getpid(), signal.SIGTERM)"
        self.assert_no_comparison('stock: ended by signal 15', stock=crash, leap=crash)
        fail = "if '#synth' in text: status = 1; answers = []; print('no memory', file=sys.stderr)"
        self.assert_no_comparison('stock: exit status 1: no memory', stock=fail, leap=fail)

    def test_a_side_that_is_not_done_in_time(self) -> None:
        def changes(slow: set[str]) -> list[tuple[str, str]]:
            def elaborate(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
                if command[0] in slow:
                    raise subprocess.TimeoutExpired(command, run.TIMEOUT)
                return subprocess.CompletedProcess(command, 0, '', '')
            with tempfile.TemporaryDirectory() as work, unittest.mock.patch('run.subprocess.run', elaborate):
                return run.Case('x', '', [], [], Path(work), (run.Side(['stock'], {}), run.Side(['leap'], {}))).changes([])
        self.assertEqual(changes({'leap'}), [('exit status 0', f'not done after {run.TIMEOUT} s')])
        for slow in ({'stock'}, {'stock', 'leap'}):
            with self.assertRaises(run.NoComparison):
                changes(slow)

    def test_programs_that_do_not_answer_are_no_comparison(self) -> None:
        self.assert_no_comparison('stock does not answer', stock='answers = []', leap='answers = []')
        self.assert_no_comparison('leap does not answer: exit status 1', leap="status = 1; answers = []; print('no toolchain set', file=sys.stderr)")

    def test_a_native_library_that_is_not_made_is_no_comparison(self) -> None:
        self.assert_no_comparison('native.sh', native='exit 1')
        self.assert_no_comparison('leap does not answer: exit status 1', native='true')

    def test_a_prelude_that_stock_speaks_about_is_no_comparison(self) -> None:
        self.assert_no_comparison('stock on the prelude', stock="answers += [] if text.startswith('#check') else [(1, 'warning', 'unused')]")

    def test_what_leap_says_early_is_no_difference(self) -> None:
        self.assertEqual(self.run_with("print('x (not finished): 1:0: error', file=sys.stderr)")[1], [])
        # But it has to say it on stderr.
        self.assertTrue(self.run_with("if '#synth' in text: print('x (not finished): 1:0: error')")[1])

    def test_an_accepted_difference_is_none_and_hides_no_other(self) -> None:
        accepted = json.dumps([{'component': 'instance search', 'lines': 'Hashable\n=>\nWRONG', 'reason': 'a test'}])
        self.assertEqual(self.run_with(answer('Hashable', 'WRONG'), accepted=accepted)[1], [])
        found = self.run_with(answer('Hashable', 'WRONG') + '; ' + answer('BEq', 'WRONG'), accepted=accepted)[1]
        self.assertEqual({d['declaration'].split('#synth ')[1].split()[0] for d in found}, {'BEq'})

    def test_no_files_are_refused_and_a_generator_named_twice_runs_once(self) -> None:
        self.assertNotEqual(self.run_with(args=('--files', '0'))[0].returncode, 0)
        self.assertIn('2 files of', self.run_with(args=('--files', '2', '--generator', 'instances'))[0].stdout)


class ShownTest(unittest.TestCase):
    def test_variables_are_numbered_by_their_place(self) -> None:
        self.assertEqual(run.shown('?m.41 = ?m.41', 'x'), run.shown('?m.7 = ?m.7', 'x'))
        self.assertNotEqual(run.shown('?m.1 = ?m.1', 'x'), run.shown('?m.7 = ?m.8', 'x'))
        self.assertEqual(run.shown('?m.4 : Sort ?u.4, _fvar.9', 'x'), '?m.1 : Sort ?u.1, _fvar.1')

    def test_only_the_files_own_module_goes(self) -> None:
        self.assertEqual(run.shown('_private.views0_1.0.f', 'views0_1'), run.shown('_private._unknown.0.f', 'views0_1'))
        self.assertNotEqual(run.shown('_private.Lean.A.0.f', 'x'), run.shown('_private.Lean.B.0.f', 'x'))
        self.assertEqual(run.shown('h._@._stdin.12._hygCtx._hyg.3', 'x'), 'h._@._hygCtx._hyg.3')
        self.assertNotEqual(run.shown('h._@.Init.Prelude.12._hygCtx._hyg.3', 'x'), run.shown('h._@.Init.Core.12._hygCtx._hyg.3', 'x'))


class AcceptedTest(unittest.TestCase):
    """The entries of accepted.json, with the lines they are for."""

    def rest(self, component: str, stock: str, leap: str) -> tuple[list[str], list[str]]:
        accepted = [x for x in json.loads((HERE / 'accepted.json').read_text()) if x['component'] == component]
        nothing = run.Side([], {})
        return run.Case('', '', [], accepted, Path(), (nothing, nothing)).without_accepted(stock.split('\n'), leap.split('\n'))

    def test_the_parameter_information_of_a_private_constant(self) -> None:
        def unknown(constant: str, of: str) -> str:
            return f'{constant}, getFunInfo, exported: ! Unknown constant `_private.{of}`'

        def note(of: str) -> str:
            return f'\n\nNote: A private declaration `{of}` (from the current module) exists but would need to be public to access here.'
        stock = 'privDef, getFunInfo, exported: 1'
        ours = unknown('privDef', 'privDef') + note('privDef')
        self.assertEqual(self.rest('exported view', stock, ours), ([], []))
        self.assertEqual(self.rest('exported view', 'privDef alone, getFunInfo, exported: 1', unknown('privDef alone', 'privDef')), ([], []))
        # Two of them, one after the other.
        self.assertEqual(self.rest('exported view', f'{stock}\nPriv.a, getFunInfo, exported: 1', f'{ours}\n{unknown("Priv.a", "Priv.a")}'), ([], []))
        for other in (unknown('shownDef', 'privDef'), unknown('privDef', 'Priv.a'), unknown('privDef', 'privDef') + note('Priv.a'), 'privDef, getFunInfo, exported: 2'):
            self.assertNotEqual(self.rest('exported view', stock, other), ([], []), other)
        self.assertNotEqual(self.rest('exported view', 'shownDef, getFunInfo, exported: 1', unknown('shownDef', 'shownDef')), ([], []))
        matcher = "hiddenMatch's value"
        self.assertEqual(self.rest('exported view', f'{matcher}, getFunInfo, exported: 5', unknown(matcher, 'hiddenMatch.match_1') + note('hiddenMatch.match_1')), ([], []))
        self.assertNotEqual(self.rest('exported view', f'{matcher}, getFunInfo, exported: 5', unknown(matcher, 'privDef')), ([], []))
        self.assertNotEqual(self.rest('exported view', f'{matcher}, inferType, exported: Nat', unknown(matcher, 'hiddenMatch.match_1').replace('getFunInfo', 'inferType')), ([], []))
        # What stands beside it stays.
        self.assertEqual(self.rest('exported view', stock, f'{ours}\nhiddenDef, whnf: WRONG'), ([], ['hiddenDef, whnf: WRONG']))
        self.assertEqual(self.rest('exported view', f'{stock}\nhiddenDef, whnf: 2', ours), (['hiddenDef, whnf: 2'], []))
        self.assertNotEqual(self.rest('exported view', stock, f'hiddenDef, whnf: WRONG\n{ours}'), ([], []))

    def test_the_mark_of_a_call_of_the_function_being_defined(self) -> None:
        stock, ours = '      And (@d8.go α2 n) (@Eq α2 x x)', '      And (d8.go α2 n) (@Eq α2 x x)'
        self.assertEqual(self.rest('universe names', stock, ours), ([], []))
        for a, b in ((stock, ours.replace('go α2', 'go')), (stock, ours.replace('go α2', 'go α1')), (stock, ours.replace('@Eq', 'Eq')), (ours, stock),
                     ('  @id α0 n', '  id α0 n'), ('constant d8.eq_def.[] : @d8.go α2 n', 'constant d8.eq_def.[] : d8.go α2 n')):
            self.assertNotEqual(self.rest('universe names', a, b), ([], []), b)
        self.assertEqual(self.rest('universe names', stock, f'{ours}\nWRONG'), ([], ['WRONG']))


if __name__ == '__main__':
    unittest.main()
