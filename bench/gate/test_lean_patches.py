#!/usr/bin/env python3
"""Unit tests for bench/gate/lean-patches.py."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import unittest

SCRIPT = Path(__file__).resolve().parent / "lean-patches.py"
_spec = importlib.util.spec_from_file_location("lean_patches", SCRIPT)
assert _spec is not None and _spec.loader is not None
lp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(lp)


class LeanPatchesTests(unittest.TestCase):
    def test_parse_valid_table(self) -> None:
        rows = lp.parse_patches(
            "# comment\n4.37.0\t" + "a" * 40 + "\t0x40100000\n4.37.1\t" + "b" * 40 + "\t0x40100010\n",
            "4.37.0",
        )
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows[0][0], "4.37.0")
        self.assertEqual(rows[1][0], "4.37.1")
        self.assertEqual(rows[1][3], 0x40100010)

    def test_rejects_mismatched_base_or_line_or_order(self) -> None:
        h = "a" * 40
        with self.assertRaisesRegex(ValueError, "must match"):
            lp.parse_patches(f"4.37.1\t{h}\t0x40100010\n", "4.37.0")
        with self.assertRaisesRegex(ValueError, "not a patch on Lean line"):
            lp.parse_patches(f"4.37.0\t{h}\t0x40100000\n4.38.0\t{h}\t0x40100010\n", "4.37.0")
        with self.assertRaisesRegex(ValueError, "strictly newer"):
            lp.parse_patches(f"4.37.0\t{h}\t0x40100000\n4.37.0\t{h}\t0x40100000\n", "4.37.0")
        with self.assertRaisesRegex(ValueError, "hex githash"):
            lp.parse_patches("4.37.0\tnotahash\t0x40100000\n", "4.37.0")
        with self.assertRaisesRegex(ValueError, "openssl_version"):
            lp.parse_patches(f"4.37.0\t{h}\t40100000\n", "4.37.0")

    def test_version_string_only_verifier(self) -> None:
        a = b"header" + b"prefix doc/reference/4.37.0/find suffix"
        b = b"header" + b"prefix doc/reference/4.37.1/find suffix"
        self.assertTrue(lp.verify_version_string_only(a, b, "4.37.0", "4.37.1", 6))
        c = b"header" + b"prefix doc/reference/4.37.1/find CHANGED"
        self.assertFalse(lp.verify_version_string_only(a, c, "4.37.0", "4.37.1", 6))


if __name__ == "__main__":
    unittest.main()
