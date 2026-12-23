"""validate-part.sh's fixture_leftovers, the function's own text, over processes of a stand-in tree whose target is a link."""
import os
import re
import shutil
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / 'validate-part.sh'
FUNCTION = re.search(r'^ *fixture_leftovers\(\) \{\n.*?^      \}\n', SCRIPT.read_text(), re.M | re.S).group(0)
# As the part has it: the script's options, and the exit trap, whose rm must run.
PART = 'set -euo pipefail\ntree=$1 tmp=$2\n' + FUNCTION + "trap 'fixture_leftovers; rm -rf \"$tmp\"' EXIT\ntrap 'exit 143' TERM\n"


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
        """The part's exit status, its stderr and its seconds, with BODY as its work."""
        start = time.monotonic()
        r = subprocess.run(['bash', '-c', PART + body, '_', self.root / 'tree', self.root / 'tmp'], capture_output=True,
                           text=True, timeout=60)
        self.assertFalse((self.root / 'tmp').exists(), r.stderr)
        return r.returncode, r.stderr, time.monotonic() - start

    def test_a_runner_and_the_children_it_keeps_starting_go_and_another_program_stays(self):
        for source, target in (('sleep', self.binaries / 'child'), ('bash', self.binaries / 'runner'), ('sleep', self.root / 'real/other')):
            shutil.copy(shutil.which(source), target)
        other = subprocess.Popen([self.root / 'real/other', '30'])
        runner = subprocess.Popen([self.root / 'tree/leap/target/fixtures/runner', '-c',
                                   f"while :; do '{self.binaries}/child' 30 & sleep 0.02; done"], stderr=subprocess.DEVNULL)
        while len(self.running(self.binaries)) < 5:
            time.sleep(0.02)
        self.assertEqual(self.part('kill -TERM $$')[0], 143)
        runner.wait(timeout=10)
        self.assertEqual(self.running(self.binaries), [])
        self.assertIsNone(other.poll())
        other.kill()
        other.wait()

    def test_a_process_that_outlives_its_signal_ends_the_sweeps(self):
        shutil.copy(shutil.which('sleep'), self.binaries / 'child')
        child = subprocess.Popen([self.binaries / 'child', '30'])
        status, stderr, seconds = self.part('kill() { [ "$1" = -9 ] || command kill "$@"; }\nkill -TERM $$')
        self.assertEqual(status, 143)
        self.assertIn('left after five sweeps', stderr)
        self.assertLess(seconds, 30)
        child.kill()
        child.wait()

    def test_a_target_that_does_not_resolve_ends_nothing_and_fails_nothing(self):
        (self.root / 'tree/leap/target').unlink()
        (self.root / 'tree/leap/target').symlink_to(self.root / 'gone')
        status, stderr, _ = self.part('kill() { [ "$1" != -9 ] || echo swept >&2; [ "$1" = -9 ] || command kill "$@"; }\nkill -TERM $$')
        self.assertEqual(status, 143)
        self.assertIn('does not resolve', stderr)
        self.assertNotIn('swept', stderr)


if __name__ == '__main__':
    unittest.main()
