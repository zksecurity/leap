"""ignored-tests.sh with stand-ins for cargo, lake and the test executables, judged by the real verdict.py."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
CARGO = """#!/bin/bash
case "$*" in *lean-rt/Cargo.toml*) name=rt status=${RT_BUILD:-0} ;; *) name=elab status=${ELAB_BUILD:-0} ;; esac
echo '{"reason": "build-script-executed"}'
[ "$status" = 0 ] || exit "$status"
echo '{"executable": "'"$TREE/$name"'", "profile": {"test": true}, "manifest_path": "'"$TREE"'/leap/Cargo.toml"}'
"""
# A test executable: its tests are NAME_TESTS; what one does is its name's end.
TESTS = """#!/bin/bash
name=${0##*/}
if [ "$1" = --list ]; then
  tests=${name}_TESTS status=${name}_LIST
  for t in ${!tests}; do echo "$t: test"; done
  echo; echo "2 tests, 0 benchmarks"
  exit "${!status:-0}"
fi
echo "running 1 test"
case $3 in
  *ok) echo "test $3 ... ok" ;;
  *fails) echo "test $3 ... FAILED"; exit 101 ;;
  *aborts) echo "test $3 ... ok"; exit 134 ;;
  *vanishes) echo "some output" ;;
  *exits) printf 'test %s ... ok\nleft ... test %s ... ok' "$3" "$3"; exit 3 ;;
  *crashes) echo "Segmentation fault"; exit 139 ;;
esac
"""


class IgnoredTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.top = Path(tmp.name)
        self.tree, self.out = self.top / "tree", self.top / "out"
        for name, text in {"bin/cargo": CARGO, "bin/lake": '#!/bin/bash\nexit "${LAKE:-0}"\n', "tree/elab": TESTS, "tree/rt": TESTS,
                           "tree/leap/lean-meta/x": "", "tree/bench/snap-schema.py": "print('schema')\n",
                           "scratch/verif-elab/comppoly-env/lean-path.txt": "/lib\n"}.items():
            (self.top / name).parent.mkdir(parents=True, exist_ok=True)
            (self.top / name).write_text(text)
            (self.top / name).chmod(0o755)

    def run_it(self, *named: str, **env: str) -> tuple[int, dict[str, bool] | None, str]:
        """The script's exit status, each test's result, and the verdict of the CI's unit job on it."""
        env = {**os.environ, "PATH": f"{self.top / 'bin'}:{os.environ['PATH']}", "SCRATCH": str(self.top / "scratch"), "TREE": str(self.tree),
               "elab_TESTS": "a::ok b::ok", "rt_TESTS": "rt::ok", **env}
        status = subprocess.run(["bash", str(HERE / "ignored-tests.sh"), str(self.tree), str(self.out / "ignored"), *named], env=env,
                                capture_output=True, timeout=60).returncode
        (self.out / "shards.txt").write_text(f"ignored {status} 0 stateless\n")
        (self.out / "planned.txt").write_text("ignored\n")
        (self.out / "revision").write_text("0123\n")
        judged = subprocess.run([sys.executable, "-B", str(HERE / "gate/verdict.py"), str(self.out)], capture_output=True, text=True, timeout=60)
        self.assertEqual(judged.returncode == 0, "PASSES" in judged.stdout, judged.stderr)
        path = self.out / "ignored/ignored.jsonl"
        rows = {r["test"]: r["pass"] for r in map(json.loads, path.read_text().splitlines())} if path.is_file() else None
        return status, rows, judged.stdout

    def validated(self) -> dict[str, bool]:
        """The results that main's validation reads from the logs, with validate-part.sh's own reader."""
        reader = (HERE / "validate-part.sh").read_text().split('python3 - "$out/fixtures.log" "$d" <<\'EOF\'\n')[1].split("\nEOF\n")[0]
        log, read = self.out / "fixtures.log", self.out / "read"
        read.mkdir()
        log.write_text("".join(f.read_text() for f in sorted((self.out / "ignored/ignored").glob("*.log"))))
        subprocess.run([sys.executable, "-c", reader, str(log), str(read)], check=True)
        return {r["test"]: r["pass"] for r in map(json.loads, (read / "results.jsonl").read_text().splitlines())}

    def test_all_pass(self) -> None:
        status, rows, verdict = self.run_it()
        self.assertEqual((status, rows), (0, {"a::ok": True, "b::ok": True, "rt::ok": True}))
        self.assertIn("PASSES", verdict)

    def test_named_ones_alone(self) -> None:
        self.assertEqual(self.run_it("b::ok", "other")[1], {"b::ok": True})

    def test_a_test_passes_only_with_its_line_and_exit_0(self) -> None:
        tests = ("a::ok", "a::fails", "a::aborts", "a::exits", "a::vanishes", "a::crashes")
        status, rows, verdict = self.run_it(elab_TESTS=" ".join(tests))
        self.assertEqual((status, rows), (0, {t: t == "a::ok" for t in tests} | {"rt::ok": True}))
        self.assertIn("5 failures", verdict)
        again, = [line.split("#")[0].split() for line in verdict.splitlines() if "rerun.sh ignored" in line]
        self.assertEqual(sorted(again[2:]), sorted(tests[1:]))
        self.assertEqual(self.validated(), rows)
        self.assertRegex((self.out / "read/a::aborts.report").read_text(), r"^exit 134, .*\n  running 1 test\n  test a::aborts \.\.\. ok$")

    def test_a_list_that_may_lack_tests_fails(self) -> None:
        # After an earlier run that passed, whose lists must not stand in.
        schema, path = self.tree / "bench/snap-schema.py", self.top / "scratch/verif-elab/comppoly-env/lean-path.txt"
        for file in (schema, path):
            with self.subTest(file.name):
                self.assertEqual(self.run_it()[0], 0)
                kept = file.read_text()
                file.unlink()
                self.assertEqual(self.run_it()[:2], (1, None))
                self.assertFalse((self.out / "ignored/ignored.txt").exists())
                file.write_text(kept)
        for why in ({"ELAB_BUILD": "101"}, {"RT_BUILD": "101"}, {"elab_LIST": "1"}, {"rt_LIST": "1"}, {"LAKE": "1"}):
            with self.subTest(why):
                self.assertEqual(self.run_it()[0], 0)
                status, rows, verdict = self.run_it(**why)
                self.assertEqual((status, rows), (1, None))
                self.assertIn("FAILS", verdict)
                self.assertFalse((self.out / "ignored/ignored.txt").exists())


if __name__ == "__main__":
    unittest.main()
