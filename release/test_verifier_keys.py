"""python3 -m unittest test_verifier_keys, in release/: verifier-keys.py against programs that say which keys they have."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
KEYS, OTHER = "ab" * 32, "cd" * 32
SAYS = '[ "$1" = --keys ] && echo {keys} || echo "{releases}"'


class VerifierKeys(unittest.TestCase):
    def check(self, says: str, pins: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as d:
            verifier = Path(d) / "leap-claim-verifier"
            verifier.write_text(f"#!/bin/sh\n{says}\n")
            verifier.chmod(0o755)
            (Path(d) / "build.rs").write_text(pins)
            return subprocess.run([sys.executable, "-B", HERE / "verifier-keys.py", verifier, d], capture_output=True, text=True)

    def test_the_same_keys_pass(self) -> None:
        self.assertEqual(self.check(SAYS.format(keys=KEYS, releases="1 2"), f'for &b in b"vlean:on-default:hash6:vk1:{KEYS}" {{').returncode, 0)

    def test_everything_else_fails(self) -> None:
        pin = f'b"vlean:on-default:hash6:vk1:{KEYS}"'
        for says, pins, why in [(f"echo {OTHER}", pin, "the kernel pins"), ("echo", pin, "does not say"), (f"echo {KEYS}; exit 1", pin, "CalledProcessError"),
                                (f"echo {KEYS}", "", "pins 0 sets"), (f"echo {KEYS}", pin + pin, "pins 2 sets"),
                                (SAYS.format(keys=KEYS, releases="0 1"), pin, "clear-release"), (SAYS.format(keys=KEYS, releases="x"), pin, "which releases")]:
            result = self.check(says, pins)
            self.assertNotEqual(result.returncode, 0, why)
            self.assertIn(why, result.stderr)

    def test_the_kernel_here_has_one_pin(self) -> None:
        sys.path.insert(0, str(HERE))
        pinned = __import__("verifier-keys").pinned
        self.assertRegex(pinned(HERE.parent / "kernel"), "^[0-9a-f]{64}$")


if __name__ == "__main__":
    unittest.main()
