"""prepare.sh and run.sh in a checkout whose kernel, export, `perf` and `time` are stood in: what run.sh measures is what prepare.sh made."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
# The kernel says which source it was built from, and declines an input that says so.
BUILD = '''#!/bin/bash
cd "$(dirname "$0")"; mkdir -p target/release; [ ! -e broken ] || exit 1
printf '#!/bin/bash\\necho "built from %s"; ! grep -q decline\\n' "$(cat source)" > target/release/leap-kernel; chmod +x target/release/leap-kernel
'''
STUBS = {
    'perf': '#!/bin/bash\nwhile [ "$1" != -- ]; do [ "$1" != -o ] || out=$2; shift; done; shift; "$@"; s=$?; echo "7,,instructions:u" > "$out"; exit $s\n',
    'curl': '#!/bin/sh\nexit 1\n',
}


class Run(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.tree, self.cache, self.out = self.tmp / 'leap', self.tmp / 'home/.cache/kernel-arena', self.tmp / 'out'
        for d in (self.tree / 'bench/kernel-arena', self.tree / 'kernel', self.cache, self.tmp / 'bin'):
            d.mkdir(parents=True)
        for name in ('prepare.sh', 'run.sh'):
            shutil.copy2(HERE / name, self.tree / 'bench/kernel-arena')
        for path, text in ((self.tree / 'kernel/build.sh', BUILD), (self.tree / 'bench/kernel-arena/export.sh', '#!/bin/sh\necho export > "$1/mathlib.ndjson"\n'),
                           *((self.tmp / 'bin' / n, t) for n, t in STUBS.items())):
            path.write_text(text)
            path.chmod(0o755)
        (self.tree / '.gitignore').write_text('/kernel/target/\n')
        self.env = {**os.environ, 'HOME': str(self.tmp / 'home'), 'PATH': f"{self.tmp / 'bin'}:{os.environ['PATH']}", 'GIT_CONFIG_GLOBAL': '/dev/null',
                    **{f'GIT_{w}_{k}': 't' for w in ('AUTHOR', 'COMMITTER') for k in ('NAME', 'EMAIL')}}
        self.git('init', '-q')
        self.a = self.commit('A')

    def git(self, *args):
        return subprocess.run(['git', '-C', self.tree, *args], env=self.env, check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, source, export='export'):
        (self.tree / 'kernel/source').write_text(source)
        (self.tree / 'bench/kernel-arena/mathlib.ndjson.sha256').write_text(f"{hashlib.sha256(f'{export}\n'.encode()).hexdigest()}  mathlib.ndjson\n")
        self.git('add', '.')
        self.git('commit', '-qm', source)
        return self.git('rev-parse', 'HEAD')

    def script(self, name, *args):
        return subprocess.run(['bash', self.tree / 'bench/kernel-arena' / name, *args], env=self.env, capture_output=True, text=True)

    def measured(self):
        shutil.rmtree(self.out, ignore_errors=True)
        r = self.script('run.sh', self.out)
        if r.returncode:
            self.assertIn('run prepare.sh first', r.stderr)
            self.assertFalse((self.out / 'result.json').exists())
            return None
        return json.loads((self.out / 'result.json').read_text())

    def test_only_what_was_prepared_is_measured(self):
        kernel = self.tree / 'kernel/target/release/leap-kernel'
        self.assertIsNone(self.measured())
        self.assertEqual(self.script('prepare.sh').returncode, 0)
        self.assertEqual(self.measured()['revision'], self.a)
        self.assertEqual((self.out / 'check.log').read_text(), 'built from A\n')
        # Another commit's kernel, built in between.
        b = self.commit('B')
        self.assertIsNone(self.measured())
        subprocess.run([self.tree / 'kernel/build.sh'], check=True)
        self.assertIsNone(self.measured())
        self.git('checkout', '-q', self.a)
        self.assertIsNone(self.measured())
        self.assertEqual(self.script('prepare.sh').returncode, 0)
        self.assertEqual(self.measured()['revision'], self.a)
        # No kernel, and none after a build that failed.
        kernel.unlink()
        self.assertIsNone(self.measured())
        self.git('checkout', '-q', b)
        (self.tree / 'kernel/broken').touch()
        self.assertNotEqual(self.script('prepare.sh').returncode, 0)
        self.assertIsNone(self.measured())
        (self.tree / 'kernel/broken').unlink()
        # A build that says it is done and leaves none.
        build = self.tree / 'kernel/build.sh'
        build.write_text('#!/bin/sh\n')
        self.assertNotEqual(self.script('prepare.sh').returncode, 0)
        self.assertFalse((self.tree / 'kernel/target/arena-build').exists())
        build.write_text(BUILD)
        self.assertEqual(self.script('prepare.sh').returncode, 0)
        self.assertEqual(self.measured()['revision'], b)
        # Another export.
        (self.cache / 'mathlib.ndjson').write_text('other')
        self.assertIsNone(self.measured())
        self.assertEqual(self.script('prepare.sh').returncode, 0)
        self.assertEqual(self.measured()['exit'], 0)

    def test_a_kernel_that_declines_has_a_result(self):
        (self.tree / 'bench/kernel-arena/export.sh').write_text('#!/bin/sh\necho decline > "$1/mathlib.ndjson"\n')
        declined = self.commit('C', 'decline')
        self.assertEqual(self.script('prepare.sh').returncode, 0)
        result = self.measured()
        self.assertEqual((result['revision'], result['exit'], result['output']), (declined, 1, 'built from C\n'))

    def test_an_export_that_is_not_the_arena_s_prepares_nothing(self):
        self.commit('D', 'another')
        self.assertNotEqual(self.script('prepare.sh').returncode, 0)
        self.assertIsNone(self.measured())


if __name__ == '__main__':
    unittest.main()
