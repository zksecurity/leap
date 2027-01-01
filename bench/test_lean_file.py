"""lean-file.py: what each run finds, with a `lean` stood in."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name('lean-file.py')
# Logs its home, the toolchains there, the version, the file's sum, how much the home has, and whether what an earlier run left still goes on.
LEAN = '''#!/bin/sh
here=$(dirname "$0")
echo "$HOME $(ls "$HOME/.cache/leap/toolchains") $(cat lean-toolchain) $(cksum < "$1" | cut -d' ' -f1) $(ls "$HOME" | wc -l) $(ls "$here" | grep -c going)" >> "$here/runs"
touch "$HOME/used"
[ ! -e "$here/leaves" ] || { touch "$here/going"; (sleep .1; rm "$here/going") & }
[ ! -e "$here/fails" ]
'''


class LeanFile(unittest.TestCase):
    def measured(self, arm, *steps, make=()):
        """What lean-file.py says of ARM at each of STEPS, its last status, what it said, and each step's runs."""
        with tempfile.TemporaryDirectory() as tmp:
            at = Path(tmp)
            (at / 'code/leap-scratch/ml-check').mkdir(parents=True)
            (at / 'code/leap-scratch/ml-check/lean-toolchain').write_text('leanprover/lean4:v4.99.0\n')
            lean = at / ('.elan/bin/lean' if arm == 'stock' else 'release/bin/lean')
            lean.parent.mkdir(parents=True)
            lean.write_text(LEAN)
            lean.chmod(0o755)
            for f in make:
                (lean.parent / f).touch()
            outs, runs = [], []
            for step in steps:
                r = subprocess.run([sys.executable, '-B', SCRIPT, arm if arm == 'stock' else at / 'release', step, at / 'dir', at / 'out.json'], env={**os.environ, 'HOME': tmp},
                                   capture_output=True, text=True)
                outs.append(json.loads((at / 'out.json').read_text()) if r.returncode == 0 else None)
                runs.append([l.split(' ') for l in (lean.parent / 'runs').read_text().splitlines()][sum(map(len, runs)):])
            return outs, r.returncode, r.stderr, runs

    def test_every_run_has_a_changed_file_and_the_home_asked_for(self):
        for arm, toolchains in (('stock', ''), ('release', 'leanprover--lean4---v4.99.0')):
            outs, status, _, (warm, filled, new) = self.measured(arm, 'warm-up', 'filled', 'new')
            self.assertEqual((status, len(warm), len(filled), len(new)), (0, 3, 27, 27))
            for out in outs[1:]:
                self.assertEqual((len(out['rounds']), sorted(out['rounds'])[4]), (9, out['wallSeconds']))
            every = warm + filled + new
            self.assertEqual(len({r[3] for r in every}), 57)
            self.assertEqual({(r[1], r[2]) for r in every}, {(toolchains, 'leanprover/lean4:v4.99.0')})
            self.assertEqual(({r[0] for r in filled}, {r[4] for r in filled}), ({warm[0][0]}, {'1'}))
            self.assertEqual((len({r[0] for r in new}), {r[4] for r in new}), (27, {'0'}))

    def test_what_a_run_leaves_going_ends_before_the_next_starts_and_is_not_timed(self):
        outs, status, _, runs = self.measured('stock', 'warm-up', 'filled', make=('leaves',))
        self.assertEqual((status, {r[5] for step in runs for r in step}), (0, {'0'}))

    def test_a_run_that_fails_ends_it(self):
        _, status, said, [runs] = self.measured('stock', 'warm-up', make=('fails',))
        self.assertEqual((status, len(runs)), (1, 1))
        self.assertIn('exited 1', said)


if __name__ == '__main__':
    unittest.main()
