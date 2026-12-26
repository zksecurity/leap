"""Unit tests for bench/leap-build/compiled-programs.py."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location(
    "compiled_programs", Path(__file__).with_name("compiled-programs.py")
)
assert SPEC and SPEC.loader
MOD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MOD)


class CompiledProgramsTests(unittest.TestCase):
    def test_is_launcher_checks_trailer(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            launcher = p / "launcher"
            launcher.write_bytes(b"\x7fELF...payload" + b"LEAPEXE1")
            native = p / "native"
            native.write_bytes(b"\x7fELF...native-binary")
            short = p / "short"
            short.write_bytes(b"ELF")
            self.assertTrue(MOD.is_launcher(launcher))
            self.assertFalse(MOD.is_launcher(native))
            self.assertFalse(MOD.is_launcher(short))
            self.assertFalse(MOD.is_launcher(p / "missing"))

    def test_normalize_output_strips_measurement_numbers(self) -> None:
        a = "measurement: compress 0.123 s\nok\n"
        b = "measurement: compress 0.456 s\nok\n"
        self.assertEqual(MOD.normalize_output(a), MOD.normalize_output(b))
        self.assertNotEqual(MOD.normalize_output("ok\n"), MOD.normalize_output("err\n"))

    def test_extract_fallback_reason(self) -> None:
        log = "warning: Main: using the launcher because Lean.Environment: l_Lean_importModules may load modules at run time\n"
        self.assertEqual(
            MOD.extract_fallback_reason(log),
            "Lean.Environment: l_Lean_importModules may load modules at run time",
        )
        self.assertIsNone(MOD.extract_fallback_reason("✔ Built hello\n"))

    def test_parse_init_sh(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            init = Path(tmp) / "foo.lean.init.sh"
            init.write_text('TEST_ARGS=("a" "b c")\nTEST_EXIT=nonzero\nexport LEAN_STACK_SIZE_KB=8192\n')
            meta = MOD.parse_init_sh(init)
            self.assertEqual(meta["args"], ["a", "b c"])
            self.assertEqual(meta["exit"], "nonzero")
            self.assertEqual(meta["env"].get("LEAN_STACK_SIZE_KB"), "8192")

    def test_row_passed(self) -> None:
        ok = {
            "stock_build_rc": 0,
            "leap_build_rc": 0,
            "stock_exists": True,
            "leap_exists": True,
            "leap_native": True,
            "exit_match": True,
            "output_match": True,
        }
        self.assertTrue(MOD.row_passed(ok, require_native=True))
        launcher = {**ok, "leap_native": False}
        self.assertFalse(MOD.row_passed(launcher, require_native=True))
        self.assertTrue(MOD.row_passed(launcher, require_native=False))
        self.assertTrue(MOD.row_passed({"skipped": "no_compile"}, require_native=True))


if __name__ == "__main__":
    unittest.main()
