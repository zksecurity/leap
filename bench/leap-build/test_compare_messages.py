import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('compare_messages', Path(__file__).with_name('compare-messages.py'))
compare_messages = importlib.util.module_from_spec(spec)
spec.loader.exec_module(compare_messages)
difference = compare_messages.difference

h0 = ('warning', 461, 4, '`simp at h0 h1` is a flexible tactic modifying `h0`.')
h1 = ('warning', 461, 4, '`simp at h0 h1` is a flexible tactic modifying `h1`.')
later = ('warning', 470, 2, 'Unused variable `x`.')

ka_workspace = 'kernel-aeneas'
ka_pin = 'fe087c5ccc3e58bb26715a8b1a1339ea7d969686'
audit_33410 = ('info', 97, 0, 'Axiom audit: checked 33410 proof declarations; 41 allowed axioms used')
audit_33411 = ('info', 97, 0, 'Axiom audit: checked 33411 proof declarations; 41 allowed axioms used')
audit_pair = [(audit_33410, audit_33411)]


def run_compare_fixture(modules_stock_leap, inputs_text=None):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        stock_file = root / 'stock.jsonl'
        stock_file.write_text(''.join(
            json.dumps({
                'module': mod,
                'messages': [{'level': lvl, 'message': f'{mod.replace(".", "/")}.lean:{ln}:{col}: {txt}'}
                             for lvl, ln, col, txt in theirs],
            }) + '\n'
            for mod, theirs, _ours in modules_stock_leap
        ))
        build_dir = root / '.lake/leap/build'
        build_dir.mkdir(parents=True)
        if inputs_text is not None:
            (root / 'inputs.txt').write_text(inputs_text)
        (build_dir / 'status.jsonl').write_text(''.join(
            json.dumps({'module': mod, 'status': 'built'}) + '\n'
            for mod, _theirs, _ours in modules_stock_leap
        ))
        for mod, _theirs, ours in modules_stock_leap:
            (build_dir / f'{mod}.messages').write_text(''.join(
                f'{ln}:{col}-{ln}:{col + 1}: {lvl}: {txt}\n' for lvl, ln, col, txt in ours
            ))
        out_file = root / 'out.jsonl'
        compare_messages.compare(str(stock_file), str(root), str(out_file))
        return {r['module']: r for r in map(json.loads, out_file.read_text().splitlines())}


class CompareMessagesTest(unittest.TestCase):
    def test_messages_at_one_position_compare_as_a_multiset(self):
        self.assertIsNone(difference([h0, h1, later], [h1, h0, later]))

    def test_messages_at_different_positions_keep_their_order(self):
        self.assertIsNotNone(difference([h0, later], [later, h0]))

    def test_a_missing_message_at_one_position_differs(self):
        self.assertEqual(difference([h0, h1], [h1])['counts'], [2, 1])

    def test_messages_at_a_deviated_position_are_left_out_on_both_sides(self):
        self.assertIsNone(difference([h0, later], [h1, later], {(461, 4)}))
        self.assertIsNone(difference([h0, h1, later], [h1, later], {(461, 4)}))
        self.assertIsNotNone(difference([h0, later], [h0], {(461, 4)}))

    def test_the_deviation_file_parses(self):
        self.assertIsInstance(compare_messages.deviations(), dict)

    def test_the_alternates_file_parses_with_exact_pinned_audit_pair(self):
        alts = compare_messages.alternates()
        key = (ka_workspace, ka_pin, 'Proof.Audit.Axioms')
        self.assertIn(key, alts)
        self.assertEqual(alts[key], audit_pair)

    def test_alternate_pair_accepts_only_demonstrated_33410_33411_pair(self):
        self.assertIsNone(difference([audit_33410], [audit_33410], alternate_pairs=audit_pair))
        self.assertIsNone(difference([audit_33410], [audit_33411], alternate_pairs=audit_pair))
        self.assertIsNone(difference([audit_33411], [audit_33410], alternate_pairs=audit_pair))
        self.assertIsNone(difference([audit_33411], [audit_33411], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_stale_33409_and_other_counts(self):
        audit_33409 = ('info', 97, 0, 'Axiom audit: checked 33409 proof declarations; 41 allowed axioms used')
        audit_33408 = ('info', 97, 0, 'Axiom audit: checked 33408 proof declarations; 41 allowed axioms used')
        audit_33412 = ('info', 97, 0, 'Axiom audit: checked 33412 proof declarations; 41 allowed axioms used')
        self.assertIsNotNone(difference([audit_33409], [audit_33410], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33409], [audit_33411], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33409], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33408], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33412], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_changed_allowed_axioms_count(self):
        allowed_40 = ('info', 97, 0, 'Axiom audit: checked 33411 proof declarations; 40 allowed axioms used')
        allowed_42 = ('info', 97, 0, 'Axiom audit: checked 33411 proof declarations; 42 allowed axioms used')
        allowed_42_same_n = ('info', 97, 0, 'Axiom audit: checked 33410 proof declarations; 42 allowed axioms used')
        self.assertIsNotNone(difference([audit_33410], [allowed_40], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [allowed_42], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [allowed_42_same_n], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_missing_and_extra_messages(self):
        extra = ('info', 97, 0, 'extra note')
        self.assertIsNotNone(difference([audit_33410], [], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([], [audit_33411], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33411, extra], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33411, audit_33411], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_different_severity_and_location(self):
        warn = ('warning', 97, 0, audit_33411[3])
        err = ('error', 97, 0, audit_33411[3])
        wrong_line = ('info', 96, 0, audit_33411[3])
        wrong_col = ('info', 97, 1, audit_33411[3])
        self.assertIsNotNone(difference([audit_33410], [warn], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [err], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [wrong_line], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [wrong_col], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_forbidden_axiom_errors(self):
        forbidden = ('error', 97, 0, 'Axiom audit: Proof.Foo depends on forbidden axiom sorryAx')
        self.assertIsNotNone(difference([audit_33410], [forbidden], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33411, forbidden], alternate_pairs=audit_pair))

    def test_compare_applies_alternate_pair_only_to_pinned_workspace_project_and_module(self):
        pinned_inputs = f'Workspace {ka_workspace}\nProject {ka_pin}\n'
        results = run_compare_fixture([
            ('Proof.Audit.Axioms', [audit_33410], [audit_33411]),
            ('Proof.Audit.Other', [audit_33410], [audit_33411]),
        ], inputs_text=pinned_inputs)
        self.assertTrue(results['Proof.Audit.Axioms']['messagesCompatible'])
        self.assertFalse(results['Proof.Audit.Other']['messagesCompatible'])

    def test_compare_rejects_other_project_pin_with_identical_messages(self):
        other_pin = f'Workspace {ka_workspace}\nProject 12c7bc6000000000000000000000000000000000\n'
        results = run_compare_fixture([('Proof.Audit.Axioms', [audit_33410], [audit_33411])], inputs_text=other_pin)
        self.assertFalse(results['Proof.Audit.Axioms']['messagesCompatible'])

    def test_compare_rejects_other_workspace_with_identical_pin_and_messages(self):
        other_ws = f'Workspace other-project\nProject {ka_pin}\n'
        results = run_compare_fixture([('Proof.Audit.Axioms', [audit_33410], [audit_33411])], inputs_text=other_ws)
        self.assertFalse(results['Proof.Audit.Axioms']['messagesCompatible'])

    def test_compare_fails_closed_when_build_identity_is_missing_or_incomplete(self):
        for inputs_text in (None, '', f'Workspace {ka_workspace}\n', f'Project {ka_pin}\n',
                            f'Workspace {ka_workspace}\nProject none\n'):
            results = run_compare_fixture([('Proof.Audit.Axioms', [audit_33410], [audit_33411])],
                                          inputs_text=inputs_text)
            self.assertFalse(results['Proof.Audit.Axioms']['messagesCompatible'])

    def test_a_module_that_only_plugins_need_is_not_compared(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            state = root / '.lake/leap/build'
            state.mkdir(parents=True)
            for module in ('Lib.A', 'Plugin'):
                with (state / 'status.jsonl').open('a') as rows:
                    rows.write(json.dumps({'module': module, 'status': 'built'}) + '\n')
                (state / f'{module}.messages').write_text('')
            (root / 'stock.jsonl').write_text(json.dumps({'module': 'Lib.A', 'messages': []}) + '\n')
            for plugins, compared in ((None, {'Lib.A': True, 'Plugin': False}), ('Plugin', {'Lib.A': True})):
                if plugins:
                    (root / 'plugins.jsonl').write_text(json.dumps({'module': plugins, 'status': 'built'}) + '\n')
                compare_messages.compare(root / 'stock.jsonl', root, root / 'out.jsonl')
                rows = map(json.loads, (root / 'out.jsonl').read_text().splitlines())
                self.assertEqual({r['module']: r['messagesCompatible'] for r in rows}, compared)


if __name__ == '__main__':
    unittest.main()
