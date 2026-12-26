import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import comparison
import count

RECIPE = {'profile': 'measure', 'flags': '-Ctarget-cpu=x86-64-v3'}


class ComparisonTest(unittest.TestCase):
    def test_a_build_is_the_recorded_one_or_none(self):
        with tempfile.TemporaryDirectory() as tmp:
            binary, record = Path(tmp) / 'leap-elab', Path(tmp) / 'build.json'
            binary.write_bytes(b'one')
            self.assertIsNone(comparison.build(binary))
            record.write_text(json.dumps({'recipe': RECIPE, 'binaries': {'leap-elab': hashlib.sha256(b'one').hexdigest()}}))
            self.assertEqual(comparison.recipe(comparison.build(binary)), 'flags=-Ctarget-cpu=x86-64-v3 profile=measure')
            # Another build's binary put in its place has no record.
            binary.write_bytes(b'two')
            self.assertIsNone(comparison.build(binary))

    def test_only_known_and_equal_conditions_compare(self):
        a = {'build': comparison.recipe({'recipe': RECIPE}), 'CPU': 'A', 'lanes': 0}
        self.assertIsNone(comparison.unlike(a, dict(a)))
        self.assertEqual(comparison.unlike(a, a | {'CPU': 'B'}), 'CPU differs: A before, B after')
        self.assertEqual(comparison.unlike(a, a | {'CPU': None}), 'CPU unknown after')
        self.assertEqual(comparison.unlike(a | {'build': None}, a | {'build': None}), 'build unknown on both sides')
        self.assertEqual(comparison.unlike(a, {k: v for k, v in a.items() if k != 'CPU'}), 'CPU unknown after')
        self.assertEqual(comparison.unlike({}, a), 'no record of how it was measured before')
        self.assertEqual(comparison.unlike({}, {}), 'no record of how it was measured on both sides')
        release = comparison.recipe({'recipe': RECIPE | {'profile': 'release'}})
        self.assertIn('build differs', comparison.unlike(a, a | {'build': release}))

    def test_a_part_knows_its_build_only_when_it_is_its_trees(self):
        here = Path(__file__).resolve().parent
        head = subprocess.run(['git', '-C', here, 'rev-parse', 'HEAD'], check=True, capture_output=True, text=True).stdout.strip()
        with tempfile.TemporaryDirectory() as tmp:
            binary, results = Path(tmp) / 'leap-elab', Path(tmp) / 'results'
            binary.write_bytes(b'one')
            results.mkdir()
            (results / 'status.jsonl').write_text('{"module": "M"}\n')
            for commit, known in ((head, True), ('0' * 40, False)):
                (Path(tmp) / 'build.json').write_text(json.dumps({'commit': commit, 'recipe': RECIPE, 'binaries': {'leap-elab': hashlib.sha256(b'one').hexdigest()}}))
                made = comparison.part(binary, here, results)
                self.assertEqual(made.pop('build') is not None, known)
                self.assertNotIn(None, made.values())
            # The cores it was measured on, by the scripts' default too.
            on = {}
            for cpus in ('', '0-7', '8-15'):
                with mock.patch.dict(os.environ, BENCH_CPUS=cpus):
                    on[cpus] = comparison.part(binary, here, results) | {'build': 'known'}
            self.assertIsNone(comparison.unlike(on[''], on['0-7']))
            self.assertEqual(comparison.unlike(on['0-7'], on['8-15']), 'CPUs differs: 0-7 before, 8-15 after')

    def test_a_difference_comes_with_the_noise_of_one_binary(self):
        self.assertEqual(count.judged({'base': [1000, 1000], 'candidate': [1010, 1010]}), (1.0, 0.0))
        change, noise = count.judged({'base': [1000, 1000], 'candidate': [990, 1012]})
        self.assertLess(change, noise)


if __name__ == '__main__':
    unittest.main()
