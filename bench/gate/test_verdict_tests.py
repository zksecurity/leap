"""verdict.py's judgement of the Lean tests, a failed one's second run alone (shard-core-tests.sh) included."""
from __future__ import annotations

import json
from pathlib import Path
import runpy
import sys
import tempfile
from typing import Any
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lean-tests"))
import run  # noqa: E402

VERDICT = str(HERE / "verdict.py")
DEVIATION = (HERE.parent / "lean-tests/deviations.tsv").read_text().split("\t")[0]


class Tests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        # Stock passes four tests, whose modules the two shards take in turns.
        prep = self.out / "prep"
        (prep / "inputs/modules").mkdir(parents=True)
        (prep / "stock.jsonl").write_text("")
        names = ["a", "b", "c", DEVIATION.removeprefix("elab/").removesuffix(".lean")]
        (prep / "inputs/modules/modules.txt").write_text("".join(f"elab.{n}\n" for n in names))
        self.names = names
        before = run.PREP
        run.PREP = prep
        self.addCleanup(setattr, run, "PREP", before)

    def shard(self, k: int, failing: tuple[str, ...], where: str = "tests", names: list[str] | None = None) -> None:
        path = self.out / where / f"ours-{k}.jsonl"
        path.parent.mkdir(parents=True, exist_ok=True)
        rows = [{"dir": "elab", "name": n, "pass": n not in failing, "status": "failed", "reason": f"{n} broke"}
                for n in (self.names[k::2] if names is None else names)]
        path.write_text("".join(json.dumps(r) + "\n" for r in rows))

    def judge(self) -> tuple[list[Any], list[str]]:
        failures: list[Any] = []
        return failures, runpy.run_path(VERDICT)["tests"](self.out, failures)

    def test_every_test_passes(self) -> None:
        self.shard(0, ())
        self.shard(1, ())
        self.assertEqual(self.judge(), ([], []))

    def test_a_test_that_fails_twice_fails(self) -> None:
        self.shard(0, ("a",))
        self.shard(1, ())
        self.shard(0, ("a",), "tests/again/1", ["a"])
        self.assertEqual(self.judge(), ([("tests", "elab/a.lean", "failed: a broke")], []))

    def test_a_test_that_passes_alone_is_unsteady(self) -> None:
        self.shard(0, ("a",))
        self.shard(1, ("b",))
        self.shard(0, (), "tests/again/1", ["a"])
        self.shard(0, ("b",), "tests/again/2", ["b"])
        self.assertEqual(self.judge(), ([("tests", "elab/b.lean", "failed: b broke")], ["elab/a.lean: failed: a broke"]))

    def test_a_shard_that_lacks_a_test_fails(self) -> None:
        self.shard(0, ())
        self.shard(1, (), names=["b"])
        self.assertEqual(self.judge(), ([("tests", "shard 1", "1/2 tests recorded")], []))

    def test_a_known_deviation_is_no_failure_and_does_not_run_again(self) -> None:
        self.shard(0, ("c",))
        self.shard(1, (self.names[3],))
        self.assertEqual(self.judge()[0], [("tests", "elab/c.lean", "failed: c broke")])
        self.assertEqual(run.failed(self.out / "tests"), {"elab/c.lean"})


if __name__ == "__main__":
    unittest.main()
