import os
from pathlib import Path
import re
import subprocess
import tempfile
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


if __name__ == '__main__':
    unittest.main()
