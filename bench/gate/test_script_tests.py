"""Unit tests for bench/gate/script-tests.py."""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "script-tests.py"
PASSING = "import unittest\nfrom beside import VALUE\n\n\nclass T(unittest.TestCase):\n    def test(self):\n        self.assertEqual(VALUE, 1)\n"


class ScriptTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        subprocess.run(["git", "init", "-q", str(self.repo)], check=True)
        self.write("a/beside.py", "VALUE = 1\n")
        self.write("a/test_good.py", PASSING)

    def write(self, name: str, text: str) -> None:
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        subprocess.run(["git", "-C", str(self.repo), "add", name], check=True)

    def run_it(self) -> tuple[int, str]:
        done = subprocess.run([sys.executable, "-B", str(SCRIPT)], cwd=self.repo, capture_output=True, text=True)
        return done.returncode, done.stdout

    def test_a_file_runs_in_its_directory(self) -> None:
        status, output = self.run_it()
        self.assertEqual(status, 0, output)
        self.assertIn("1 of 1 files passed", output)

    def test_a_failing_file_is_named_with_its_output(self) -> None:
        self.write("b/test_bad.py", PASSING.replace("from beside import VALUE", "VALUE = 2"))
        status, output = self.run_it()
        self.assertEqual(status, 1)
        self.assertIn("AssertionError: 2 != 1", output)
        self.assertIn("failed: b/test_bad.py", output)

    def test_a_file_without_tests_fails(self) -> None:
        self.write("b/test_none.py", "")
        self.assertEqual(self.run_it()[0], 1)


if __name__ == "__main__":
    unittest.main()
