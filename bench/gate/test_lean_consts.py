#!/usr/bin/env python3
"""Unit tests for bench/gate/lean-consts.py."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("lean_consts", HERE / "lean-consts.py")
assert spec is not None and spec.loader is not None
lc = importlib.util.module_from_spec(spec)
sys.modules["lean_consts"] = lc
spec.loader.exec_module(lc)


class TestLeanConsts(unittest.TestCase):
    def test_strip_comments_and_cfg_tests_preserves_lines(self) -> None:
        src = (
            'fn live() {\n'
            '    // "Commented.Fake";\n'
            '    /* "BlockComment.Fake" /* nested */ */\n'
            '    let _ = self.mk_const_app("Nat.zero", &[], &[]);\n'
            '}\n'
            '#[cfg(test)]\n'
            'mod tests {\n'
            '    fn t() {\n'
            '        let _ = (\'{\', r#"}"#);\n'
            '        let _ = "TestOnly.Fake";\n'
            '    }\n'
            '}\n'
            'fn after() {\n'
            '    let _ = "Lean.HasNotBit";\n'
            '}\n'
        )
        sites = lc.extract_sites("leap/src/elab/example.rs", src)
        self.assertEqual([(s.raw, s.line) for s in sites], [("Nat.zero", 4), ("Lean.HasNotBit", 14)])

    def test_extracts_all_qualified_strings_tables_omega_and_skips_non_consts(self) -> None:
        src = (
            'fn f() {\n'
            '    match name {\n'
            '        "BitVec.smtSDiv" => 1,\n'
            '        _ => 0,\n'
            '    };\n'
            '    let _ = ("Int.instSub", "RunMain.lean", "Leap.helper", "_private.LeapMeta.0.foo");\n'
            '    let _ = self.qg(k, "Expr.const", "Lean.Expr.const");\n'
            '    let _ = self.mk_const_app("HEq", &[], &[]);\n'
            '    let _ = self.oapp("Coeffs.get", &[]);\n'
            '    let _ = self.m.n("x");\n'
            '}\n'
        )
        sites = lc.extract_sites("leap/src/elab/example.rs", src)
        by_raw = {s.raw: s for s in sites}
        self.assertEqual(set(by_raw), {"BitVec.smtSDiv", "Int.instSub", "Lean.Expr.const", "HEq", "Coeffs.get"})
        self.assertEqual(
            by_raw["Coeffs.get"].candidates,
            ("Lean.Omega.Coeffs.get", "Lean.Omega.Constraint.Coeffs.get", "Coeffs.get"),
        )

        known_src = 'known! {\n    nat = "Nat",\n    nat_add = "Nat.add",\n}\n'
        known_sites = lc.extract_sites("leap/src/known.rs", known_src)
        self.assertEqual([s.raw for s in known_sites], ["Nat", "Nat.add"])

    def test_check_sites_flags_missing_and_stale_allowlist(self) -> None:
        sites = [
            lc.Site("leap/src/a.rs", 10, "Nat.hasNotBit", ("Nat.hasNotBit",)),
            lc.Site(
                "leap/src/b.rs",
                20,
                "Coeffs.get",
                ("Lean.Omega.Coeffs.get", "Lean.Omega.Constraint.Coeffs.get", "Coeffs.get"),
            ),
            lc.Site("leap/src/c.rs", 30, "Allowed.NonConst", ("Allowed.NonConst",)),
        ]
        missing = {"Nat.hasNotBit", "Lean.Omega.Constraint.Coeffs.get", "Coeffs.get"}
        allow = {"Allowed.NonConst": "ok", "Unused.Entry": "stale"}
        unresolved, stale = lc.check_sites(sites, missing, allow)
        self.assertEqual([s.raw for s in unresolved], ["Nat.hasNotBit"])
        self.assertEqual(stale, ["Unused.Entry"])


if __name__ == "__main__":
    unittest.main()
