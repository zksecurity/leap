"""window.py's reading of the CPUs a measured build is given."""
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import window


class BenchWidth(unittest.TestCase):
    def width(self, spec, usable=range(16)):
        with mock.patch.object(window.os, 'sched_getaffinity', return_value=set(usable)):
            return window.bench_width(spec)

    def test_eight_or_sixteen_cores_wherever_they_are(self):
        self.assertEqual([self.width(s) for s in ('0-7', '8-15', '0-3,8-11', '0-15')], [8, 8, 8, 16])

    def test_other_counts_and_cores_the_job_does_not_have_end_it(self):
        for spec, usable in (('0-3', range(16)), ('0-11', range(16)), ('0-15', range(8)), ('0-7', range(8, 16))):
            with self.assertRaises(SystemExit, msg=spec):
                self.width(spec, usable)

    def test_a_script_gets_the_width_or_a_failure(self):
        ask = lambda spec: subprocess.run([sys.executable, '-B', window.__file__, '--width', spec], capture_output=True, text=True)
        self.assertNotEqual(ask('0').returncode, 0)
        self.assertIn('expected 8 or 16', ask('0').stderr)
        self.assertEqual(ask('0').stdout, '')

    def test_the_counters_leave_room_for_leaps_own_three(self):
        self.assertLessEqual(len(window.EVENTS) + 3, 6)


if __name__ == '__main__':
    unittest.main()
