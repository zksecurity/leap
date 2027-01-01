"""validate-part.sh's fixture_leftovers, the function's own text, over processes of a stand-in tree whose target is a link, and
its comparison of the native and the interpreted build, the script's own text, over stand-in outputs."""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / 'validate-part.sh'
FUNCTION = re.search(r'^ *fixture_leftovers\(\) \{\n.*?^      \}\n', SCRIPT.read_text(), re.M | re.S).group(0)
# As the part has it: the script's options, and the exit trap, whose rm must run.
PART = 'set -euo pipefail\ntree=$1 tmp=$2\n' + FUNCTION + "trap 'fixture_leftovers; rm -rf \"$tmp\"' EXIT\ntrap 'exit 143' TERM\n"

SUITE = re.search(r'^ *suite\(\) \{\n.*?^      \}\n', SCRIPT.read_text(), re.M | re.S).group(0)
COMPARISON = re.search(r"files\.report\" <<'EOF'\n(# Every output file.*?)^EOF$", SCRIPT.read_text(), re.M | re.S).group(1)


class Suite(unittest.TestCase):
    def test_the_suite_runs_its_ignored_tests_too_in_each_round(self):
        """A test that is listed and has no result counts as lost (validate-board.sh)."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'leap').mkdir()
            (root / 'cargo').write_text('#!/bin/sh\necho "$*"\n')
            (root / 'cargo').chmod(0o755)
            subprocess.run(['bash', '-euo', 'pipefail', '-c', 'tree=$1 out=$1 tmp=$1 requests=$1/requests; PATH=$1:$PATH\n' + SUITE + 'suite; suite --exact a b', '_', root], check=True)
            ran = [line.split(' -- ')[1] for line in (root / 'fixtures.log').read_text().splitlines()]
            self.assertEqual(ran, ['--include-ignored', '--include-ignored --exact a b'])


class FixtureLeftovers(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.binaries = self.root / 'real/fixtures'
        self.binaries.mkdir(parents=True)
        (self.root / 'tree/leap').mkdir(parents=True)
        (self.root / 'tree/leap/target').symlink_to(self.root / 'real')
        (self.root / 'tmp').mkdir()
        self.addCleanup(self.end)

    def running(self, directory):
        """The live processes whose executable is below DIRECTORY."""
        found = []
        for exe in Path('/proc').glob('[0-9]*/exe'):
            try:
                if os.readlink(exe).startswith(f'{directory}/'):
                    found.append(int(exe.parts[2]))
            except OSError:
                pass
        return found

    def end(self):
        for pid in self.running(self.root):
            try:
                os.kill(pid, 9)
            except ProcessLookupError:
                pass

    def part(self, body):
        """The part's exit status and its stderr, with BODY as its work."""
        r = subprocess.run(['bash', '-c', PART + body, '_', self.root / 'tree', self.root / 'tmp'], capture_output=True,
                           text=True, timeout=300)
        self.assertFalse((self.root / 'tmp').exists(), r.stderr)
        return r.returncode, r.stderr

    def test_a_runner_and_the_children_it_keeps_starting_go_and_another_program_stays(self):
        for source, target in (('sleep', self.binaries / 'child'), ('bash', self.binaries / 'runner'), ('sleep', self.root / 'real/other')):
            shutil.copy(shutil.which(source), target)
        # All live longer than the sweeps take on any machine.
        other = subprocess.Popen([self.root / 'real/other', '600'])
        runner = subprocess.Popen([self.root / 'tree/leap/target/fixtures/runner', '-c',
                                   f"while :; do '{self.binaries}/child' 600 & sleep 0.02; done"], stderr=subprocess.DEVNULL)
        deadline = time.monotonic() + 60
        while len(self.running(self.binaries)) < 5:
            self.assertIsNone(runner.poll())
            self.assertLess(time.monotonic(), deadline, 'the runner started no five processes')
            time.sleep(0.02)
        self.assertEqual(self.part('kill -TERM $$')[0], 143)
        runner.wait(timeout=60)
        self.assertEqual(self.running(self.binaries), [])
        self.assertIsNone(other.poll())
        other.kill()
        other.wait()

    def test_a_process_that_outlives_its_signal_ends_the_sweeps(self):
        shutil.copy(shutil.which('sleep'), self.binaries / 'child')
        child = subprocess.Popen([self.binaries / 'child', '600'])  # longer than the sweeps take on any machine
        status, stderr = self.part('kill() { [ "$1" = -9 ] || command kill "$@"; }\nkill -TERM $$')
        self.assertEqual(status, 143)
        self.assertIn('left after five sweeps', stderr)
        self.assertIsNone(child.poll())
        child.kill()
        child.wait()

    def test_a_target_that_does_not_resolve_ends_nothing_and_fails_nothing(self):
        (self.root / 'tree/leap/target').unlink()
        (self.root / 'tree/leap/target').symlink_to(self.root / 'gone')
        status, stderr = self.part('kill() { [ "$1" != -9 ] || echo swept >&2; [ "$1" = -9 ] || command kill "$@"; }\nkill -TERM $$')
        self.assertEqual(status, 143)
        self.assertIn('does not resolve', stderr)
        self.assertNotIn('swept', stderr)


class InterpComparison(unittest.TestCase):
    ROW = {'module': 'A', 'status': 'built', 'compatible': True, 'elapsedMs': 1, 'instructions': 5, 'memory': 7}

    def compared(self, native, interpreted):
        """What the comparison says of the output files NATIVE and INTERPRETED, {name: text}."""
        with tempfile.TemporaryDirectory() as tmp:
            for side, files in (('a', native), ('b', interpreted)):
                for name, text in files.items():
                    (Path(tmp) / side / name).parent.mkdir(parents=True, exist_ok=True)
                    (Path(tmp) / side / name).write_text(text)
            return subprocess.run([sys.executable, '-c', COMPARISON, f'{tmp}/a', f'{tmp}/b'], check=True, capture_output=True, text=True).stdout.splitlines()

    def status(self, **changed):
        return {'status.jsonl': json.dumps({**self.ROW, **changed}) + '\n', 'A.messages': 'm', 'A.log': 'l'}

    def test_measurements_and_logs_are_no_difference(self):
        self.assertEqual(self.compared(self.status(), {**self.status(elapsedMs=2, instructions=6, memory=8), 'A.log': 'other', 'deps/x': '1'}), [])

    def test_another_result_is_a_difference(self):
        self.assertEqual(self.compared(self.status(), self.status(compatible=False)), ['status.jsonl: differs'])
        self.assertEqual(self.compared(self.status(), {**self.status(), 'A.messages': 'n'}), ['A.messages: differs'])
        self.assertEqual(self.compared(self.status(), {**self.status(), 'B.messages': ''}), ['B.messages: only in the interpreted run'])
        self.assertEqual(self.compared({}, {}), ['no outputs'])


if __name__ == '__main__':
    unittest.main()
