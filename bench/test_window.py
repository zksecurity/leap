"""window.py's reading of the CPUs a measured build is given."""
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import window


class BenchWidth(unittest.TestCase):
    def width(self, spec, usable=range(16)):
        with mock.patch.object(window.os, 'sched_getaffinity', return_value=set(usable)):
            return window.bench_width(spec)

    def test_eight_or_sixteen_cores_wherever_they_are(self):
        self.assertEqual([self.width(s) for s in ('0-7', '8-15', '0-3,8-11', '0-15')], [8, 8, 8, 16])

    def test_other_counts_and_cores_the_job_does_not_have_end_it(self):
        for spec, usable in (('0-3', range(16)), ('0-11', range(16)), ('0-15', range(8)), ('0-7', range(8, 16))):
            with self.assertRaises(SystemExit, msg=spec):
                self.width(spec, usable)

    def test_a_script_gets_the_width_or_a_failure(self):
        ask = lambda spec: subprocess.run([sys.executable, '-B', window.__file__, '--width', spec], capture_output=True, text=True)
        self.assertNotEqual(ask('0').returncode, 0)
        self.assertIn('expected 8 or 16', ask('0').stderr)
        self.assertEqual(ask('0').stdout, '')

    def test_a_file_builds_counters_leave_room_for_leaps_own_five(self):
        events, = re.findall(r'sampled\.sh" "\$d\.peak" "\$cpus" --events (\S+)', Path(window.__file__).with_name('validate-builds.sh').read_text())
        self.assertLessEqual(len(events.split(',')) + 5, 6)

    def test_a_window_counts_the_events_asked_for(self):
        def perf(command):
            events = command[command.index('-e') + 1].split(',')
            Path(command[command.index('-o') + 1]).write_text('# started\n\n' + ''.join(
                '1500.5,msec,task-clock,1500500000,100.00,,\n' if e == 'task-clock' else f'12345,,{e},1500500000,100.00,,\n' for e in events))
            return mock.Mock(returncode=0)
        cpu = min(os.sched_getaffinity(0))
        for asked, counted in (([], window.EVENTS), (['--events', 'instructions:u'], ['instructions:u'])):
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / 'window.json'
                with mock.patch.object(window.subprocess, 'run', perf), mock.patch.object(window.sys, 'argv', ['window.py', '--cpus', str(cpu), *asked, str(out), 'true']), \
                        self.assertRaises(SystemExit) as ended:
                    window.main()
                self.assertEqual(ended.exception.code, 0)
                record = json.loads(out.read_text())
                self.assertEqual(record['counters'], {e: {'count': 12345, 'runNs': 1500500000, 'enabledPercent': 100.0} for e in counted})
                self.assertEqual(record['ownSeconds'], 1.5005)


if __name__ == '__main__':
    unittest.main()
