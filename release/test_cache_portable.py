"""Tests of release/cache-portable.py: python3 -B -m unittest discover -s release -p 'test_*.py'."""
import copy
import importlib.util
import json
import os
import tempfile
import unittest
from pathlib import Path
from typing import Any, Callable
from unittest import mock

_spec = importlib.util.spec_from_file_location("cache_portable", Path(__file__).with_name("cache-portable.py"))
assert _spec is not None and _spec.loader is not None
cache_portable = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(cache_portable)

KEY = "ab" * 32
Change = Callable[[dict[str, Any]], object]


class PortableTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = Path(os.path.realpath(self.enterContext(tempfile.TemporaryDirectory())))
        self.cache, self.dirs = tmp / "cache", [str(tmp / "ws"), str(tmp / "ws2")]
        (self.cache / "index").mkdir(parents=True)

    def entry(self, directory: str) -> dict[str, Any]:
        root = f"{directory}/.lake/packages/p"
        return {"artifact": "11", "messages": "", "self_digests": ["1"], "source_path": f"{root}/P/A/B.lean", "real_source_path": f"{root}/P/A/B.lean",
                "reads": [{"kind": "abs", "path": f"{root}/P.lean", "hash": "22"}, {"kind": "cwd", "path": "x", "hash": None}]}

    def run_with(self, change: Change = lambda e: None, marker: dict[str, Any] | None = None) -> dict[str, Any]:
        """KEY's index entry after the second build's entry went through CHANGE."""
        index = self.cache / "index"
        (index / KEY).write_text(json.dumps(marker or {"path_dependent": True}))
        for n, directory in enumerate(self.dirs):
            e = self.entry(directory)
            source = e["source_path"]
            if n == 1:
                change(e)
            (index / cache_portable.path_key(KEY, source, os.path.realpath(source))).write_text(json.dumps(e))
        self.made, self.kept = cache_portable.portable(self.cache, "p", *self.dirs)
        result: dict[str, Any] = json.loads((index / KEY).read_text())
        return result

    def test_agreeing_builds(self) -> None:
        entry = self.run_with()
        self.assertEqual((self.made, self.kept), (["P/A/B.lean"], {}))
        self.assertEqual(entry, {"artifact": "11", "messages": "", "self_digests": ["1"], "reads": [
            {"kind": "parent_rel", "path": "../../P.lean", "hash": "22"}, {"kind": "cwd", "path": "x", "hash": None}]})

    def test_builds_that_differ_stay(self) -> None:
        def read(**fields: str) -> Change:
            return lambda e: e["reads"][0].update(fields)

        root = f"{self.dirs[1]}/.lake/packages/p"
        changes: dict[str, Change] = {
            "artifact": lambda e: e.update(artifact="12"), "messages": lambda e: e.update(messages="1:0: info: x"),
            "interface": lambda e: e.update(self_digests=["2"]), "contents": read(hash="23"), "file": read(path=f"{root}/Q.lean"),
            "outside the package": read(path=f"{self.dirs[1]}/P.lean"), "a neighbour": read(path=f"{root}2/P.lean"),
            "one names the file relatively": read(kind="parent_rel", path="../../P.lean"),
            "its source": lambda e: e.update(source_path=f"{root}/P/Other.lean"), "its canonical source": lambda e: e.update(real_source_path=f"{root}/P/Other.lean"),
            "outside the workspace": read(kind="external_abs", path="/etc/x"), "one read more": lambda e: e["reads"].append({"kind": "cwd", "path": "y", "hash": None})}
        for why, change in changes.items():
            with self.subTest(why):
                self.assertEqual(self.run_with(change), {"path_dependent": True})
                self.assertEqual((self.made, list(self.kept)), ([], ["P/A/B.lean"]))
        self.run_with(changes["artifact"])
        self.assertEqual(self.kept, {"P/A/B.lean": "its two builds differ in artifact"})

    def test_two_keys_of_one_module(self) -> None:
        # A second entry of the module, whose two builds agree too, that leap keeps to its path without an absolute read.
        other, index = "cd" * 32, self.cache / "index"
        (index / other).write_text('{"path_dependent": true}')
        for directory in self.dirs:
            entry = {**self.entry(directory), "reads": []}
            (index / cache_portable.path_key(other, entry["source_path"], entry["source_path"])).write_text(json.dumps(entry))
        self.assertNotIn("path_dependent", self.run_with())
        self.assertEqual(json.loads((index / other).read_text()), {"path_dependent": True})
        self.assertEqual((self.made, list(self.kept)), ([], ["P/A/B.lean"]))

    def test_a_marker_leap_verifies_itself_stays(self) -> None:
        marker = {"path_dependent": True, "verify": {"prefix": None}}
        self.assertEqual(self.run_with(marker=copy.deepcopy(marker)), marker)
        self.assertEqual((self.made, list(self.kept)), ([], ["P/A/B.lean"]))

    def test_on_demand_imports_marker_stays(self) -> None:
        marker = {"path_dependent": True, "on_demand_imports": True}
        self.assertEqual(self.run_with(marker=copy.deepcopy(marker)), marker)
        self.assertEqual((self.made, list(self.kept)), ([], []))

    def test_a_source_behind_a_link_stays(self) -> None:
        for directory in self.dirs:
            package = Path(directory, ".lake/packages/p")
            (package / "real").mkdir(parents=True)
            (package / "P").symlink_to("real")

        def linked(directory: str) -> dict[str, Any]:
            entry = PortableTests.entry(self, directory)
            return {**entry, "real_source_path": os.path.realpath(entry["source_path"])}

        with mock.patch.object(self, "entry", linked):
            self.assertEqual(self.run_with(), {"path_dependent": True})

    def test_a_read_by_another_than_its_canonical_path_stays(self) -> None:
        for directory in self.dirs:
            package = Path(directory, ".lake/packages/p")
            (package / "inner/sub").mkdir(parents=True)
            (package / "alias").symlink_to("inner/sub")
            # `alias/../x` is inner/x, though the path without `alias/..` names the other file of the same content.
            for file in ("x", "inner/x"):
                (package / file).write_text("one")
            (package.parent / "other").mkdir()
        # The file through a link, through a link and back, back out of the package, and files that do not exist.
        for path in ("alias/x", "alias/../x", "inner/../x", "../other/x", "alias/missing", "alias/../missing"):
            def reads(directory: str) -> dict[str, Any]:
                read = {"kind": "abs", "path": f"{directory}/.lake/packages/p/{path}", "hash": "22"}
                return {**PortableTests.entry(self, directory), "reads": [read]}

            with self.subTest(path), mock.patch.object(self, "entry", reads):
                self.assertEqual(self.run_with(), {"path_dependent": True})

        def missing(directory: str) -> dict[str, Any]:
            read = {"kind": "abs", "path": f"{directory}/.lake/packages/p/inner/missing", "hash": None}
            return {**PortableTests.entry(self, directory), "reads": [read]}

        with mock.patch.object(self, "entry", missing):
            self.assertEqual(self.run_with()["reads"], [{"kind": "parent_rel", "path": "../../inner/missing", "hash": None}])

    def test_one_parity(self) -> None:
        with self.assertRaises(SystemExit):
            cache_portable.portable(self.cache, "p", "/a/b", "/c/d")


if __name__ == "__main__":
    unittest.main()
