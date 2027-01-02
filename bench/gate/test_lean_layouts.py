#!/usr/bin/env python3
"""Unit tests for bench/gate/lean-layouts.py."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("lean_layouts", HERE / "lean-layouts.py")
assert SPEC and SPEC.loader
LL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(LL)


VIEWS_LIST_SAMPLE = """
Lean.ModuleData
Lean.MVarId
Leap.FrameSpec as FrameSpec
"""

VIEWS_RS_SAMPLE = """
pub type MVarId = Name;

impl Shape for ModuleData {
    #[inline]
    fn shape<'a>(o: Ref<'a>, todo: &mut Shapes<'a>) -> Result<(), String> {
        match Ctor::of(o) {
            Ctor::Heap { tag: 0, objs: 7, size } if size >= 65 => { Ok(()) }
            c => Err(crate::verified::bad_shape("a Lean.ModuleData", c)),
        }
    }
}
"""

LEAN_437 = {
    "Lean.ModuleData": (
        "OK",
        "Lean.ModuleData.mk[0:7:0:1;isModule=s1@0,imports=o0,constNames=o1,constants=o2,extraConstNames=o3,entries=o4,constTrie?=o5,extraConstTrie?=o6]",
    ),
    "Lean.MVarId": ("TRIVIAL", "Lean.MVarId.mk:0:0"),
    "Lean.EnvironmentHeader": (
        "OK",
        "Lean.EnvironmentHeader.mk[0:8:0:5;trustLevel=s4@0,isModule=s1@4]",
    ),
}

LEAN_436 = {
    **LEAN_437,
    "Lean.ModuleData": (
        "OK",
        "Lean.ModuleData.mk[0:5:0:1;isModule=s1@0,imports=o0,constNames=o1,constants=o2,extraConstNames=o3,entries=o4]",
    ),
}

LEAN_439 = {
    **LEAN_437,
    "Lean.EnvironmentHeader": (
        "OK",
        "Lean.EnvironmentHeader.mk[0:8:0:6;trustLevel=s4@0,isModule=s1@4,importsPermanent=s1@5]",
    ),
}


class LeanLayoutsTest(unittest.TestCase):
    def _table_for(
        self,
        rust_files: dict[str, str],
        types_map: dict[str, list[str]],
        lean_info: dict[str, tuple[str, str]],
    ) -> str:
        type_rows = {}
        file_rows = []
        for f, text in sorted(rust_files.items()):
            sites = LL.extract_sites(text)
            types = sorted(set(types_map[f]))
            for t in types:
                type_rows[t] = LL.format_layout_value(*lean_info[t])
            file_rows.append((f, types, LL.layout_digest(types, lean_info), LL.sites_digest(sites)))
        return LL.render_table(type_rows, file_rows)

    def test_clean_check_passes(self) -> None:
        files = {
            "leap/lean-rt/src/images.rs": "fn f(r: Ref) -> bool { r.scalar_field::<u8>(7, 0) != 0 }",
        }
        table = self._table_for(files, {"leap/lean-rt/src/images.rs": ["Lean.ModuleData"]}, LEAN_437)
        errs = LL.check_all("leanprover/lean4:v4.37.0", VIEWS_LIST_SAMPLE, VIEWS_RS_SAMPLE, table, files, LEAN_437)
        self.assertEqual(errs, [])

    def test_toolchain_bump_names_changed_type_and_files(self) -> None:
        files = {
            "leap/src/elab/lean_meta/env.rs": "fn mk() -> Obj { Obj::ctor(0, [a, b, c, d, e, f, g, h], 5) }",
            "leap/src/elab/lean_meta/env/realize.rs": "fn f(h: Ref) -> bool { h.scalar_field::<u8>(8, 4) != 0 }",
        }
        table = self._table_for(
            files,
            {
                "leap/src/elab/lean_meta/env.rs": ["Lean.EnvironmentHeader"],
                "leap/src/elab/lean_meta/env/realize.rs": ["Lean.EnvironmentHeader"],
            },
            LEAN_437,
        )
        errs = LL.check_all(
            "leanprover/lean4-nightly:nightly-2027-01-01",
            VIEWS_LIST_SAMPLE,
            VIEWS_RS_SAMPLE,
            table,
            files,
            LEAN_439,
        )
        self.assertEqual(len(errs), 1)
        self.assertIn("layout changed for Lean.EnvironmentHeader", errs[0])
        self.assertIn("0:8:0:5", errs[0])
        self.assertIn("0:8:0:6", errs[0])
        self.assertIn("leap/src/elab/lean_meta/env.rs", errs[0])
        self.assertIn("leap/src/elab/lean_meta/env/realize.rs", errs[0])
        self.assertIn("audit", errs[0])
        self.assertIn("seed", errs[0])

    def test_clean_cross_version_merge_caught_even_when_type_row_matches_target(self) -> None:
        # Target branch (4.36) already has `type Lean.ModuleData 0:5:0:1` and 4.36 views.rs,
        # while a `file` row for images.rs merged cleanly from 4.37 carrying 4.37's LAYOUT_HASH.
        files = {
            "leap/lean-rt/src/images.rs": "fn f(r: Ref) -> bool { r.scalar_field::<u8>(7, 0) != 0 }",
        }
        type_rows = {"Lean.ModuleData": LL.format_layout_value(*LEAN_436["Lean.ModuleData"])}
        file_rows = [(
            "leap/lean-rt/src/images.rs",
            ["Lean.ModuleData"],
            LL.layout_digest(["Lean.ModuleData"], LEAN_437),
            LL.sites_digest(LL.extract_sites(files["leap/lean-rt/src/images.rs"])),
        )]
        table = LL.render_table(type_rows, file_rows)
        views_rs_436 = VIEWS_RS_SAMPLE.replace("objs: 7, size } if size >= 65", "objs: 5, size } if size >= 49")
        errs = LL.check_all("leanprover/lean4:v4.36.0", VIEWS_LIST_SAMPLE, views_rs_436, table, files, LEAN_436)
        self.assertEqual(len(errs), 1)
        self.assertIn("file layout digest mismatch in leap/lean-rt/src/images.rs", errs[0])
        self.assertIn("0:5:0:1", errs[0])
        self.assertIn("audit", errs[0])
        self.assertIn("seed", errs[0])

    def test_unregistered_raw_access_rejected(self) -> None:
        files = {
            "leap/lean-rt/src/new_file.rs": "fn f(r: Ref) -> bool { r.scalar_field::<u8>(7, 0) != 0 }",
        }
        errs = LL.check_all("leanprover/lean4:v4.37.0", VIEWS_LIST_SAMPLE, VIEWS_RS_SAMPLE, LL.TABLE_HEADER, files, LEAN_437)
        self.assertEqual(len(errs), 1)
        self.assertIn("unregistered raw layout access in leap/lean-rt/src/new_file.rs", errs[0])

    def test_modified_offset_changes_sites_hash(self) -> None:
        files = {
            "leap/lean-rt/src/images.rs": "fn f(r: Ref) -> bool { r.scalar_field::<u8>(7, 0) != 0 }",
        }
        table = self._table_for(files, {"leap/lean-rt/src/images.rs": ["Lean.ModuleData"]}, LEAN_437)
        changed = {
            "leap/lean-rt/src/images.rs": "fn f(r: Ref) -> bool { r.scalar_field::<u8>(5, 0) != 0 }",
        }
        errs = LL.check_all("leanprover/lean4:v4.37.0", VIEWS_LIST_SAMPLE, VIEWS_RS_SAMPLE, table, changed, LEAN_437)
        self.assertEqual(len(errs), 1)
        self.assertIn("raw layout sites changed in leap/lean-rt/src/images.rs", errs[0])
        self.assertIn("audit", errs[0])

    def test_variable_rename_and_comments_do_not_change_sites_hash(self) -> None:
        src1 = """
        fn mk(a: Obj, b: Obj, x: u8) -> Obj {
            let mut o = Obj::ctor(0, [a, b], 1);
            o.set_scalar_field::<u8>(2, 0, x);
            o.field(1);
            o
        }
        """
        src2 = """
        // Renamed locals, reordered helper comment, moved lines.
        fn build(first_arg: Obj, second_arg: Obj, flag: u8) -> Obj {
            let mut out = Obj::ctor(0, [first_arg, second_arg], 1);
            out.set_scalar_field::<u8>(2, 0, flag);
            out.field(1);
            out
        }
        """
        self.assertEqual(LL.sites_digest(LL.extract_sites(src1)), LL.sites_digest(LL.extract_sites(src2)))

    def test_non_layout_field_calls_and_tests_ignored(self) -> None:
        src = """
        fn debug_and_struct(f: &mut fmt::Formatter, si: &StructInfo, name: Name, o: Ref) {
            f.debug_struct("Foo").field("bar", &name).finish();
            let _ = si.field(name);
            for i in 0..o.num_objs() { let _ = o.field(i); }
        }
        #[test]
        fn unit_only() {
            let _ = x.scalar_field::<u8>(7, 0);
        }
        #[cfg(test)]
        mod tests {
            fn helper() { let _ = x.field(3); }
        }
        """
        self.assertEqual(LL.extract_sites(src), [])

    def test_stale_row_caught(self) -> None:
        files = {
            "leap/lean-rt/src/images.rs": "fn f(r: Ref) -> bool { r.scalar_field::<u8>(7, 0) != 0 }",
        }
        table = self._table_for(files, {"leap/lean-rt/src/images.rs": ["Lean.ModuleData"]}, LEAN_437)
        migrated = {
            "leap/lean-rt/src/images.rs": "fn f(r: Ref<ModuleData>) -> bool { r.is_module() }",
        }
        errs = LL.check_all("leanprover/lean4:v4.37.0", VIEWS_LIST_SAMPLE, VIEWS_RS_SAMPLE, table, migrated, LEAN_437)
        self.assertTrue(any("stale `file` row in bench/gate/lean-layouts.tsv" in e for e in errs), errs)

    def test_reordered_same_size_fields_changes_layout_hash(self) -> None:
        a = {"Lean.Import": ("OK", "Lean.Import.mk[0:1:0:3;module=o0,importAll=s1@0,isExported=s1@1,isMeta=s1@2]")}
        b = {"Lean.Import": ("OK", "Lean.Import.mk[0:1:0:3;module=o0,isExported=s1@0,importAll=s1@1,isMeta=s1@2]")}
        self.assertNotEqual(LL.layout_digest(["Lean.Import"], a), LL.layout_digest(["Lean.Import"], b))

    def test_query_cache_avoids_second_lean_run(self) -> None:
        calls = []

        def fake_run(cmd, **_kw):
            calls.append(cmd)
            if "--version" in cmd:
                return mock.Mock(returncode=0, stdout="Lean (version 4.37.0, commit abc123)\n", stderr="")
            return mock.Mock(returncode=0, stdout="OK\tLean.ModuleData\tLean.ModuleData.mk[0:7:0:1;isModule=s1@0]\n", stderr="")

        with tempfile.TemporaryDirectory() as td, mock.patch.object(LL.subprocess, "run", side_effect=fake_run):
            cdir = Path(td)
            first = LL.query_lean_layouts("leanprover/lean4:v4.37.0", ["Lean.ModuleData"], cache_root=cdir)
            second = LL.query_lean_layouts("leanprover/lean4:v4.37.0", ["Lean.ModuleData"], cache_root=cdir)
            self.assertEqual(first, second)
            self.assertTrue(all("--install" not in c for c in calls), calls)
            lean_runs = [c for c in calls if "--run" in c]
            self.assertEqual(len(lean_runs), 1)
        self.assertEqual(LL.cache_dir().parts[-2:], ("leap-gates", "lean-layouts"))


if __name__ == "__main__":
    unittest.main()
