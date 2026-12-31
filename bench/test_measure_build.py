import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib
import unittest

HERE = Path(__file__).resolve().parent
OWN = {'9leap_elab': 'CsaA1_9leap_elab', '7lean_rt': 'CsbB2_7lean_rt', '11leap_kernel': 'CscC3_11leap_kernel'}


class Fits(unittest.TestCase):
    """measure-build.sh's `fits`, with stand-ins for LLVM's tools that print a file: the symbols of the binary, and of the profile."""

    def fits(self, binary, profile):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            tools = t / 'sysroot/lib/rustlib/the-host/bin'
            tools.mkdir(parents=True)
            for tool, argument in (('llvm-nm', 1), ('llvm-profdata', 3)):
                (tools / tool).write_text(f'#!/bin/sh\ncat "${argument}"\n')
                (tools / tool).chmod(0o755)
            for name, symbols in (('binary', binary), ('profile', profile)):
                (t / name).write_text(''.join(f'0000 t _RNv{s}4main\n' for s in symbols))
            function = re.search(r'^fits\(\) \{\n.*?^\}\n', (HERE / 'measure-build.sh').read_text(), re.M | re.S)[0]
            script = f'set -u; rustc() {{ echo {t}/sysroot; }}; pgo_host() {{ echo the-host; }}\n{function}fits "$1" "$2"'
            ran = subprocess.run(['bash', '-c', script, '_', t / 'profile', t / 'binary'], capture_output=True, text=True, env=dict(os.environ, LC_ALL='C'))
            return ran.returncode == 0, ran.stderr

    def test_a_profile_fits_the_crates_it_was_trained_on(self):
        # A crate's symbols also name others, such as leap-launch's own leap_elab, less often.
        symbols = [s for s in OWN.values() for _ in range(3)]
        self.assertEqual(self.fits([*symbols, 'CszZ9_9leap_elab'], [*symbols, 'CsyY8_9leap_elab']), (True, ''))

    def test_a_crate_with_another_identity_is_named(self):
        for crate, own in OWN.items():
            other = {**OWN, crate: f'CsqQ7_{crate}'}
            for binary, profile in ((OWN, other), (other, OWN), (OWN, {k: v for k, v in OWN.items() if k != crate}), ({k: v for k, v in OWN.items() if k != crate}, OWN)):
                fits, why = self.fits(binary.values(), profile.values())
                self.assertFalse(fits)
                self.assertIn(f'is of another {crate.lstrip("0123456789")} than', why)


class Identities(unittest.TestCase):
    """leap/pgo/rustc, the compiler's wrapper, in a checkout, with a compiler that prints its arguments."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        # Below directories named as cargo's own for the sources of others.
        self.checkout = Path(tmp.name).resolve() / 'git/checkouts/registry/src/leap'
        for package in ('leap', 'leap/lean-rt', 'leap/lean-native', 'leap/leap-sys', 'kernel', 'leap/vendor/hashbrown', 'leap/vendor/hashbrown-0.15.5'):
            (self.checkout / package).mkdir(parents=True)
        (self.checkout / 'leap/pgo').mkdir()
        (self.checkout / 'leap/target').mkdir()
        # profile.sh's.
        (self.checkout / 'leap/target/kernel').symlink_to('../../kernel')
        shutil.copy(HERE.parent / 'leap/pgo/rustc', self.checkout / 'leap/pgo/rustc')
        self.rustc = self.checkout / 'rustc'
        self.rustc.write_text('#!/bin/sh\nprintf "%s\\n" "$@"\n')
        self.rustc.chmod(0o755)

    def ran(self, manifest, name, *args):
        env = {'PATH': os.environ['PATH'], **({'CARGO_MANIFEST_DIR': str(self.checkout / manifest), 'CARGO_PKG_NAME': name} if manifest else {})}
        return subprocess.run([self.checkout / 'leap/pgo/rustc', self.rustc, *args], capture_output=True, text=True, env=env, check=True).stdout.splitlines()

    def crate(self, name, metadata, kind='lib'):
        return ['--crate-name', name, 'src/a b.rs', '--crate-type', kind, '-C', 'opt-level=3', '-C', f'metadata={metadata}', '-C', f'extra-filename=-{metadata}']

    def test_leap_s_crates_have_an_identity_that_is_not_cargo_s(self):
        packages = {'leap': 'leap-elab', 'leap/lean-rt': 'lean-rt', 'leap/lean-native': 'lean-native', 'leap/leap-sys': 'leap-sys', 'leap/target/kernel': 'leap-kernel'}
        found = set()
        for at, package in packages.items():
            crate = package.replace('-', '_')
            for name, kind in ((crate, 'lib'), (crate, 'bin'), ('build_script_build', 'bin')):
                one, two = (self.ran(at, package, *self.crate(name, m, kind)) for m in ('one', 'two'))
                identity = f'metadata={package}-{name}-{kind}'
                self.assertEqual(one, [identity if a == 'metadata=one' else a for a in self.crate(name, 'one', kind)])
                self.assertEqual(two, [identity if a == 'metadata=two' else a for a in self.crate(name, 'two', kind)])
                found.add(identity)
        self.assertEqual(len(found), 3 * len(packages))
        # They are all that the build has from the checkout.
        lock = tomllib.loads((HERE.parent / 'leap/Cargo.lock').read_text())
        self.assertEqual(sorted(p['name'] for p in lock['package'] if 'source' not in p), sorted(packages.values()))

    def test_everything_else_reaches_the_compiler_as_it_is(self):
        # Two versions of a crate in one build, vendored in the checkout.
        for manifest, metadata in (('leap/vendor/hashbrown', 'one'), ('leap/vendor/hashbrown-0.15.5', 'two')):
            self.assertEqual(self.ran(manifest, 'hashbrown', *self.crate('hashbrown', metadata)), self.crate('hashbrown', metadata))
        for manifest in (None, 'leap'):
            self.assertEqual(self.ran(manifest, 'leap-elab', '-vV'), ['-vV'])


if __name__ == '__main__':
    unittest.main()
