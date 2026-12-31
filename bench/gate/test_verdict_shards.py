"""verdict.py's shards: core-tests judges Lean core and the Lean tests, and the unit tests are a shard of their own."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

VERDICT = Path(__file__).resolve().with_name("verdict.py")


class Shards(unittest.TestCase):
    def rerun(self, part):
        gate = runpy.run_path(str(VERDICT))
        calls = []
        rerun = gate["rerun"]
        # The parts' own judgements are verdict.py's tests' business: here, which of them a rerun calls.
        for name in ("core", "tests", "unit"):
            rerun.__globals__[name] = (lambda n: lambda out, failures, *a: calls.append(n))(name)
        with tempfile.TemporaryDirectory() as tmp, self.assertRaises(SystemExit) as end:
            rerun(Path(tmp), part, [])
        return calls, end.exception.code

    def test_a_core_tests_rerun_judges_no_unit_tests(self):
        self.assertEqual(self.rerun("core-tests"), (["core", "tests"], 0))

    def test_a_unit_rerun_judges_the_unit_tests(self):
        self.assertEqual(self.rerun("unit"), (["unit"], 0))

    def test_the_unit_shard_owns_its_part(self):
        parts = runpy.run_path(str(VERDICT))["SHARD_PARTS"]
        self.assertEqual((parts["core-tests"], parts["unit"]), ({"core", "tests"}, {"unit"}))

    def test_a_swallowed_runtime_exception_fails_also_in_a_module_that_only_plugins_need(self):
        with tempfile.TemporaryDirectory() as tmp:
            shard = Path(tmp) / "mathlib-x"
            files = {"build/summary.json": [{"coverage": {"recorded": 2, "planned": 2}}],
                     "build/status.jsonl": [{"module": "Lib.A", "status": "built"}],
                     "comparison/status.jsonl": [{"module": "Lib.A", "compatible": True}],
                     "comparison/messages.jsonl": [{"module": "Lib.A", "messagesCompatible": True}]}
            for swallowed in (0, 1):
                files["build/plugins.jsonl"] = [{"module": "Plugin", "status": "built", "runtimeSwallowed": swallowed}]
                for name, rows in files.items():
                    (shard / name).parent.mkdir(parents=True, exist_ok=True)
                    (shard / name).write_text("".join(json.dumps(r) + "\n" for r in rows))
                failures = []
                runpy.run_path(str(VERDICT))["cold"](Path(tmp), "mathlib-x", failures)
                self.assertEqual([f[:2] for f in failures], [("mathlib-x", "Plugin")] * swallowed)

    def verdict(self, name, status, phase="command"):
        """The verdict's exit status, its failures' classes and its first line for a run of the shard `name` alone."""
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            for file, text in (("shards.txt", f"{name} {status} 60 cold\n"), ("planned.txt", f"{name}\n"), ("revision", "0" * 40 + "\n"),
                               (f"meta-{name}.json", json.dumps({"phase": phase}))):
                (out / file).write_text(text)
            done = subprocess.run([sys.executable, "-B", str(VERDICT), tmp], capture_output=True, text=True)
            return done.returncode, [f["class"] for f in json.loads((out / "verdict.json").read_text())["failures"]], done.stdout

    def test_stratas_tests_without_solvers_fail_through_the_runner(self):
        for status, step in ((2, "solvers"), (3, "download")):
            code, classes, said = self.verdict("strata-tests", status)
            self.assertEqual((code, classes), (3, ["runner"]))
            self.assertIn(f"in its {step} step, through the runner", said)

    def test_stratas_tests_that_fail_are_the_candidates_failure(self):
        self.assertEqual(self.verdict("strata-tests", 1)[:2], (1, ["candidate"]))
        self.assertEqual(self.verdict("strata-tests", 0)[:2], (0, []))
        self.assertEqual(self.verdict("strata-tests", 1, "data")[:2], (3, ["runner"]))

    def test_another_shards_status_says_nothing_about_the_runner(self):
        for status in (2, 3):
            self.assertEqual(self.verdict("another", status)[:2], (1, ["candidate"]))


if __name__ == "__main__":
    unittest.main()
