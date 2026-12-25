"""shard-core-tests.sh with stand-ins for its two builders: Lean core's parts, and the second run of failed tests."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "shard-core-tests.sh"
# run.py: a build fails while another one runs. `failed` lists FAILED. Each call is a line of CALLS.
RUN = r"""import fcntl, json, os, sys, time
if sys.argv[1] == 'failed':
    print(os.environ['FAILED'], end='')
    sys.exit()
out, shard, tests = sys.argv[2], sys.argv[3], sys.argv[4:]
with open('running', 'a') as lock:
    alone = True
    if tests:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            alone = False
        time.sleep(0.1)
    os.makedirs(out, exist_ok=True)
    with open(f"{out}/ours-{shard.split('/')[0]}.jsonl", 'w') as f:
        f.writelines(json.dumps({'test': t, 'alone': alone}) + '\n' for t in tests)
with open('calls', 'a') as f:
    f.write(json.dumps([shard, tests]) + '\n')
"""

# dependencies.py: a set, and a status that names what it was built over.
DEPENDENCIES = r"""import json, os, sys
out, part, rest = sys.argv[1], sys.argv[2], sys.argv[3:]
if part == 'lean':
    assert os.path.isfile(rest[1] + '/modules.txt'), rest
    rest = rest[2:]
for d in ('set', 'build'):
    os.makedirs(f'{out}/{d}')
open(f'{out}/set/modules.txt', 'w').write('set')
open(f'{out}/summary.json', 'w').write('{}')
open(f'{out}/build/status.jsonl', 'w').write(json.dumps(rest))
"""


class Again(unittest.TestCase):
    def shard(self, failed: list[str]) -> tuple[list[list[str]], list[dict[str, object]]]:
        """The tests of each second run, and its rows."""
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            for name, text in (("bench/lean-tests/run.py", RUN), ("bench/file-build/dependencies.py", DEPENDENCIES),
                               ("home/code/leap-scratch/deps/ours/modules.txt", "Init.A x\nLake x\nLeanExport x\nLean x\nStd x\n")):
                (top / name).parent.mkdir(parents=True, exist_ok=True)
                (top / name).write_text(text)
            env = {**os.environ, "HOME": str(top / "home"), "FAILED": "".join(f"{t}\n" for t in failed)}
            subprocess.run(["bash", str(SCRIPT), "out"], cwd=top, env=env, check=True, timeout=60)
            self.assertEqual([json.loads((top / f"out/core/{part}/status.jsonl").read_text()) for part in ("core", "lean")],
                             [["Init.A", "Std"], ["Lake", "Lean"]])
            calls = [json.loads(line) for line in (top / "calls").read_text().splitlines()]
            self.assertEqual(sorted(shard for shard, tests in calls if not tests), ["0/2", "1/2"])
            rows = [json.loads(line) for f in sorted((top / "out/tests/again").glob("*/ours-0.jsonl")) for line in f.read_text().splitlines()]
            return [tests for _, tests in calls if tests], rows

    def test_each_failed_test_runs_alone_and_keeps_its_result(self) -> None:
        runs, rows = self.shard(["pkg/a", "pkg/b", "elab/c d.lean"])
        self.assertEqual(runs, [["pkg/a"], ["pkg/b"], ["elab/c d.lean"]])
        self.assertEqual(rows, [{"test": t, "alone": True} for t in ("pkg/a", "pkg/b", "elab/c d.lean")])

    def test_nothing_runs_again_without_a_failure_or_with_many(self) -> None:
        self.assertEqual(self.shard([]), ([], []))
        self.assertEqual(self.shard([f"elab/{i}.lean" for i in range(11)]), ([], []))


if __name__ == "__main__":
    unittest.main()
