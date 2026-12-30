"""limited.py: a command's own exit status, and what it reports of one that takes too long, whatever happens meanwhile."""
import re
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

LIMITED = Path(__file__).with_name('limited.py')
# The script with some of it changed: `CHANGE` is code that sees it as `m`.
CHANGED = f'''
import importlib.util, sys
spec = importlib.util.spec_from_file_location('limited', {str(LIMITED)!r})
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
CHANGE
m.main()
'''


class Limited(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.path = Path(self.dir.name)
        self.report = self.path / 'report'

    def run_limited(self, seconds, *command, change=None):
        script = [LIMITED] if change is None else ['-c', CHANGED.replace('CHANGE', change)]
        begun = time.monotonic()
        out = subprocess.run([sys.executable, '-B', *script, str(seconds), self.report, *command], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=100)
        self.took = time.monotonic() - begun
        return out.returncode, out.stdout

    def python(self, seconds, code, *args, change=None):
        """What `run_limited` gives for the code, which prints process numbers, and those numbers."""
        code, out = self.run_limited(seconds, sys.executable, '-c', 'import ctypes, fcntl, os, subprocess, sys, time\n' + code, *args, change=change)
        return code, [int(n) for line in out.splitlines() for n in line.split() if re.fullmatch(r"[0-9 ]+", line)]

    def assert_ended(self, pids):
        self.assertTrue(pids)
        for pid in pids:
            self.assertFalse(Path(f'/proc/{pid}').exists(), pid)

    def test_a_command_in_time_is_as_without_it(self):
        self.assertEqual(self.run_limited(30, 'sh', '-c', 'echo A; echo B >&2; echo C; exit 7'), (7, 'A\nB\nC\n'))
        for signal, code in (('KILL', 137), ('TERM', 143)):
            self.assertEqual(self.run_limited(30, 'sh', '-c', f'kill -{signal} $$')[0], code)
        self.assertEqual(self.run_limited(30, 'sh', '-c', 'exit 124')[0], 124)
        self.assertFalse(self.report.exists(), 'a report only of what took too long')

    def test_a_lock_that_an_orphan_waits_for(self):
        code, pids = self.python(1.5, '''
a, b = open(sys.argv[1], 'w'), open(sys.argv[1], 'w')
fcntl.flock(a, fcntl.LOCK_EX)
if os.fork() == 0:
    if os.fork() == 0:
        a.close(); print(os.getpid(), flush=True); fcntl.flock(b, fcntl.LOCK_EX)
    os._exit(0)
b.close(); time.sleep(50)
''', str(self.path / 'the.lock'))
        text = self.report.read_text()
        self.assertEqual(code, 124)
        self.assertIn(f'process {pids[0]}, child of ', text)
        self.assertRegex(text, r'LOCK .*FLOCK')
        self.assertRegex(text, rf'-> FLOCK .* {pids[0]} ')
        self.assertRegex(text, rf'stacks of process {pids[0]}\n.*\n +\w*flock\w*  \[libc')
        self.assert_ended(pids)

    def test_processes_that_hide(self):
        # One without an environment in a session of its own, and one that isn't dumpable, with a child: none can be told by what it says of itself.
        code, pids = self.python(1, '''
print(subprocess.Popen(['sleep', '50'], env={}, start_new_session=True).pid, flush=True)
if os.fork() == 0:
    ctypes.CDLL(None).prctl(4, 0, 0, 0, 0)
    print(os.getpid(), subprocess.Popen(['sleep', '51']).pid, flush=True)
    os.setsid()
time.sleep(50)
''')
        text = self.report.read_text()
        self.assertEqual((code, len(pids)), (124, 3))
        for pid in pids:
            self.assertIn(f'process {pid}, child of ', text)
        self.assertIn('no stacks: ', text)
        self.assert_ended(pids)

    def test_processes_that_come_and_go(self):
        code, pids = self.python(1, 'print(os.getpid(), flush=True)\nwhile True: subprocess.run(["sh", "-c", "sleep 0.01 & sleep 0.005"])')
        self.assertEqual(code, 124)
        self.assertIn(f'process {pids[0]}, child of ', self.report.read_text())
        self.assert_ended(pids)

    def test_a_report_that_goes_wrong(self):
        sleep = 'print(os.getpid(), flush=True); time.sleep(50)'
        raising = 'def fail(*args): raise FileNotFoundError("gone")\n'
        for change in ('m.usage = fail', 'm.waits_for = fail', 'm.report = fail', 'm.Report.say = fail', 'm.threading.Thread = fail'):
            with self.subTest(change):
                code, pids = self.python(0.5, sleep, change=raising + change)
                self.assertEqual(code, 124)
                self.assert_ended(pids)
                self.assertTrue(self.report.exists(), 'which says that the time was up')
                self.report.unlink()
        # A part of it that goes wrong leaves the others.
        code, pids = self.python(0.5, sleep, change=raising + 'm.waits_for = fail')
        self.assertIn('nothing more here: FileNotFoundError: gone', self.report.read_text())
        self.assertIn(f'stacks of process {pids[0]}', self.report.read_text())

    def test_a_child_that_is_gone_when_it_is_to_be_ended(self):
        code, pids = self.python(0.5, '''
for _ in range(3): print(subprocess.Popen(['sleep', '50']).pid, flush=True)
print(os.getpid(), flush=True); time.sleep(50)
''', change='''
kill, gone = m.os.kill, []
def kill_later(pid, signal):
    if len(gone) < 3:
        gone.append(pid)
        raise ProcessLookupError
    kill(pid, signal)
m.os.kill = kill_later
''')
        self.assertEqual((code, len(pids)), (124, 4))
        self.assert_ended(pids)

    def test_the_report_has_limits(self):
        sleep = 'print(os.getpid(), flush=True); time.sleep(50)'
        # A report that is stuck, at its beginning and as it looks for the functions' names.
        for stuck in ('m.machine = lambda: m.time.sleep(60) or []', 'm.functions = lambda file: m.time.sleep(60)'):
            code, pids = self.python(0.5, sleep, change='m.REPORTING = 4\n' + stuck)
            self.assertEqual(code, 124)
            self.assertLess(self.took, 30)
            self.assert_ended(pids)
        self.assertIn(f'process {pids[0]}, child of ', self.report.read_text())
        # One that would be too long.
        code, _ = self.python(0.5, sleep, change='m.SIZE = 500')
        self.assertEqual(code, 124)
        self.assertLess(len(self.report.read_text()), 600)
        self.assertTrue(self.report.read_text().endswith('(the report is cut off here)\n'))


if __name__ == '__main__':
    unittest.main()
