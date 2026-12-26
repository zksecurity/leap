import hashlib
import json
from pathlib import Path
import tempfile
import unittest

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
        release = comparison.recipe({'recipe': RECIPE | {'profile': 'release'}})
        self.assertIn('build differs', comparison.unlike(a, a | {'build': release}))

    def test_a_difference_comes_with_the_noise_of_one_binary(self):
        self.assertEqual(count.judged({'base': [1000, 1000], 'candidate': [1010, 1010]}), (1.0, 0.0))
        change, noise = count.judged({'base': [1000, 1000], 'candidate': [990, 1012]})
        self.assertLess(change, noise)


if __name__ == '__main__':
    unittest.main()
