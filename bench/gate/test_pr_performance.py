"""PR performance gate decisions and missing data handling."""
from pathlib import Path
import runpy
import unittest

gate = runpy.run_path(str(Path(__file__).with_name("pr-performance.py")))
compare, report, check_modules = (gate[name] for name in ("compare", "report", "check_modules"))
MIB = gate["MIB"]


class Comparison(unittest.TestCase):
    def test_source_edit_and_warm_hit(self):
        rows = [dict(module=name, status="built", cached=True) for name in ("Root", "Main")]
        check_modules(rows, False)
        with self.assertRaises(ValueError):
            check_modules(rows, True)
        del rows[0]["cached"]
        check_modules(rows, True)
        with self.assertRaises(ValueError):
            check_modules(rows, False)
        for key in ("olean", "standIn"):
            with self.assertRaises(ValueError):
                check_modules([dict(rows[0], **{key: True}), rows[1]], True)

    def test_strict_limits(self):
        for before, after in ((1000, 1100), (100, 150)):
            self.assertFalse(compare([(before, after)] * 4, "wall")[-1])
            self.assertTrue(compare([(before, after + 1)] * 4, "wall")[-1])
        self.assertFalse(compare([(100 * MIB, 116 * MIB)] * 4, "memory")[-1])
        self.assertFalse(compare([(1000 * MIB, 1030 * MIB)] * 4, "memory")[-1])
        self.assertTrue(compare([(1000 * MIB, 1031 * MIB)] * 4, "memory")[-1])

    def test_balanced_pairs(self):
        # The PR only loses when it runs second.
        self.assertFalse(compare([(100, 300), (100, 100)] * 2, "wall")[-1])
        self.assertTrue(compare([(100, 300)] * 3 + [(100, 90)], "wall")[-1])
        self.assertFalse(compare([(300, 100)] * 4, "wall")[-1])
        # The pairs exceed the floor but the two medians are too close.
        self.assertFalse(compare([(100, 160), (200, 260), (300, 360), (400, 100)], "wall")[-1])

    def test_missing_data_fails(self):
        for pairs in ([], [(1, 2)] * 3, [(3, 0)] * 4, [(0, 2)] * 4):
            with self.assertRaises(ValueError):
                compare(pairs, "memory")

    def test_summary_names_each_regression(self):
        baseline = dict(wall=500, memory=200 * MIB)
        row = dict(base=dict(edit=baseline, warm=baseline),
                   merge=dict(edit=dict(baseline, wall=750, memory=250 * MIB), warm=dict(baseline, memory=250 * MIB)))
        summary, errors = report([row] * 4, "abc", "def")
        self.assertEqual(len(errors), 2)
        self.assertIn("edit wall grew from 500.0 to 750.0 ms", errors[0])
        self.assertIn("edit memory grew from 200.0 to 250.0 MiB", errors[1])
        # The warm build's memory is reported, not judged.
        self.assertIn("| Not judged", summary)
        self.assertIn("4/4 | Regression", summary)
        self.assertIn("0/4 | Pass", summary)


if __name__ == "__main__":
    unittest.main()
