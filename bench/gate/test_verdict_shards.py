"""verdict.py's shards: core-tests judges Lean core and the Lean tests, and the unit tests are a shard of their own."""
import json
from pathlib import Path
import runpy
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


if __name__ == "__main__":
    unittest.main()
