"""python3 -m unittest test_licenses, in release/: licenses.py against a small graph of crates."""
from __future__ import annotations

from collections.abc import Callable
import hashlib
import io
from pathlib import Path
import subprocess
import tarfile
import tempfile
from typing import Any
import unittest

import licenses


IM = b"\0panicked at /home/x/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/im-15.1.0/src/lib.rs\0"
PINNED = ("LICENSE", "NOTICE", "kernel/NOTICE", "release/third-party/libuv/LICENSE", "release/third-party/libuv/LICENSE-tree.h", "release/third-party/musl/COPYRIGHT")


def license_files(root: Path) -> dict[str, str]:
    """What `licenses.collect` leaves in the release ROOT, in small, and its inventory. The texts at PINNED are as the commit has them."""
    texts = {place: f"the text of {f}\n" for place, f in licenses.pinned(list(PINNED)).items()}
    texts |= {f: f"the text of {f}\n" for f in ("LICENSES", "third-party/README.md", "third-party/rust/COPYRIGHT.html", "third-party/rust/COPYRIGHT-library.html",
                                               "third-party/crates/im-15.1.0/LICENCE.md", "third-party/crates/im-15.1.0/NOTICE")}
    for f, text in texts.items():
        (root / f).parent.mkdir(parents=True, exist_ok=True)
        (root / f).write_text(text)
    return {f: hashlib.sha256(text.encode()).hexdigest() for f, text in texts.items()}


GMP = "GNU MP\n"
KIT_PINNED = ("release/kit-licenses/README.md", "release/kit-licenses/GPL-3.0.txt", "release/third-party/libuv/LICENSE", "release/third-party/libuv/LICENSE-tree.h")


def pack_kit(kit: Path, to: Path) -> None:
    """The directory KIT as executable-kit.sh packs it."""
    subprocess.run(["bash", "-c", 'set -o pipefail; tar -C "$1" -cf - kit | zstd -qf -o "$2"', "_", kit.parent, to], check=True)


def kit_files(kit: Path, mark: str) -> dict[str, str]:
    """What executable-kit.sh puts in the kit's directory KIT, in small, with MARK for its own; the texts of its commit by place, as SHA-256."""
    texts = {place: f"the text of {f}\n" for place, f in licenses.kit_pinned(list(KIT_PINNED)).items()}
    for f, text in {**texts, "LICENSE": "Lean's\n", "LICENSES": "others'\n", "lib/libgmp.a": GMP, "lib/libz.so": mark}.items():
        (kit / f).parent.mkdir(parents=True, exist_ok=True)
        (kit / f).write_text(text)
    return {place: hashlib.sha256(text.encode()).hexdigest() for place, text in texts.items()}


class Licenses(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.t = Path(tmp.name)

    def package(self, name: str, license: str | None, *files: str, source: str | None = licenses.CRATES_IO) -> dict[str, Any]:
        d = self.t / "registry" / f"{name}-1.0.0"
        for f in ("Cargo.toml", "src/lib.rs", "src/license.rs", *files):
            (d / f).parent.mkdir(parents=True, exist_ok=True)
            (d / f).write_text(f"{name}: {f}")
        return {"id": name, "name": name, "version": "1.0.0", "license": license, "source": source, "manifest_path": str(d / "Cargo.toml")}

    def test_only_what_is_linked_from_elsewhere_counts(self) -> None:
        packages = [self.package(n, "MIT", source=None if n in ("leap", "rt") else licenses.CRATES_IO) for n in ("leap", "rt", "used", "deep", "builds", "tests", "both")]

        def dep(name: str, *kinds: str | None) -> dict[str, Any]:
            return {"pkg": name, "dep_kinds": [{"kind": k} for k in kinds]}
        deps = {"leap": [dep("rt", None), dep("builds", "build"), dep("tests", "dev"), dep("both", "build", None)], "rt": [dep("used", None)],
                "used": [dep("deep", None), dep("rt", "dev")], "builds": [dep("tests", None)]}
        graph = {"packages": packages, "resolve": {"root": "leap", "nodes": [{"id": p["id"], "deps": deps.get(p["id"], [])} for p in packages]}}
        self.assertEqual([p["name"] for p in licenses.linked(graph)], ["both", "deep", "used"])

    def test_a_crate_s_texts_are_its_own_and_those_of_the_code_it_brings(self) -> None:
        zstd = self.package("zstd-sys", "BSD-3-Clause", "LICENSE.BSD-3-Clause", "zstd/LICENSE", "zstd/COPYING")
        plain = self.package("im", "MPL-2.0+", "LICENCE.md", "NOTICE")
        rows = licenses.crates({"leap": [plain, zstd], "leantar": [zstd]}, self.t / "crates")
        self.assertEqual(sorted(str(f.relative_to(self.t / "crates")) for f in (self.t / "crates").rglob("*") if f.is_file()),
                         ["im-1.0.0/LICENCE.md", "im-1.0.0/NOTICE", "zstd-sys-1.0.0/LICENSE.BSD-3-Clause", "zstd-sys-1.0.0/zstd/LICENSE"])
        self.assertEqual(rows.splitlines()[0], "| im | 1.0.0 | MPL-2.0+ | leap | https://crates.io/crates/im/1.0.0 |")
        self.assertIn("| BSD-3-Clause | leap, leantar |", rows.splitlines()[1])

    def test_a_crate_without_a_text_or_with_an_unread_license_stops_the_release(self) -> None:
        for package, why in ((self.package("bare", "MIT"), "no license text"), (self.package("copyleft", "GPL-3.0-only", "COPYING"), "GPL-3.0-only, is not among"),
                             (self.package("silent", None, "LICENSE"), "None, is not among"),
                             (self.package("fork", "MIT", "LICENSE", source="git+https://example.org/fork"), "not from crates.io")):
            with self.subTest(package["name"]), self.assertRaisesRegex(licenses.Refused, why):
                licenses.crates({"leap": [package]}, self.t / "crates")

    def test_a_binary_names_crates_that_are_linked_into_it(self) -> None:
        path = b"registry/src/index.crates.io-1949cf8c6b5b557f/"
        binary = b"\0/x/" + path + b"zstd-safe-7.4.2/src/lib.rs\0/y/" + path + b"zstd-sys-2.2.0+zstd.1.6.0/src/a.rs" + path + b"broken\0/z/hashbrown-0.15.2/src/raw.rs"
        self.assertEqual(licenses.embedded(binary), {"zstd-safe-7.4.2", "zstd-sys-2.2.0+zstd.1.6.0"})

    def wrong(self, root: Path, inventory: dict[str, str], commit: dict[str, str]) -> list[str]:
        packed = io.BytesIO()
        with tarfile.open(fileobj=packed, mode="w:gz") as tar:
            tar.add(root, "leap")
        packed.seek(0)
        with tarfile.open(fileobj=packed) as tar:
            return licenses.wrong(tar, "leap", inventory, commit)

    def test_an_archive_has_the_texts_of_its_build_and_commit(self) -> None:
        root = self.t / "root"
        for binary in licenses.BINARIES:
            (root / binary).parent.mkdir(parents=True, exist_ok=True)
            (root / binary).write_bytes(IM if binary == "bin/leantar" else b"ELF")
        whole = license_files(root)
        commit = {place: whole[place] for place in licenses.pinned(list(PINNED))}
        self.assertEqual(self.wrong(root, whole, commit), [])
        kernel, tree, im = "third-party/leap-kernel/NOTICE", "third-party/libuv/LICENSE-tree.h", "third-party/crates/im-15.1.0"
        gone = {kernel: [kernel], tree: [tree], im: [f"{im}/LICENCE.md", f"{im}/NOTICE"]}
        for what, files in gone.items():
            with self.subTest(what):
                for f in files:
                    (root / f).unlink()
                self.assertEqual(self.wrong(root, whole, commit), files)
                # Neither in the build's record: the commit has it, or a binary names the crate.
                self.assertEqual(self.wrong(root, {f: d for f, d in whole.items() if f not in files}, commit), [what])
                license_files(root)
        for f, text in (("LICENSES", ""), ("NOTICE", "other"), ("third-party/rust/more.txt", "not recorded")):
            with self.subTest(f):
                (root / f).write_text(text)
                self.assertEqual(self.wrong(root, whole, commit), [f])
                if f in whole:
                    license_files(root)
                else:
                    (root / f).unlink()
        self.assertEqual(self.wrong(root, whole | {"NOTICE": "0" * 64}, commit), ["NOTICE"])
        self.assertIn("LICENSES", self.wrong(root, {}, commit))
        (root / "bin/leantar").unlink()
        self.assertEqual(self.wrong(root, whole, commit), ["bin/leantar"])

    def test_only_one_file_in_the_release_directory_counts(self) -> None:
        root = self.t / "root"
        whole = license_files(root)
        for binary in licenses.BINARIES:
            (root / binary).parent.mkdir(parents=True, exist_ok=True)
            (root / binary).write_bytes(b"ELF")
        musl = "third-party/musl/COPYRIGHT"

        def wrong(change: Callable[[tarfile.TarFile], None], *without: str) -> list[str]:
            packed = io.BytesIO()
            with tarfile.open(fileobj=packed, mode="w") as tar:
                tar.add(root, "leap", filter=lambda m: None if m.name.removeprefix("leap/") in without else m)
                change(tar)
            packed.seek(0)
            with tarfile.open(fileobj=packed) as tar:
                return licenses.wrong(tar, "leap", whole, {})

        def link(tar: tarfile.TarFile) -> None:
            member = tarfile.TarInfo("leap/LICENSE")
            member.type, member.linkname = tarfile.SYMTYPE, "NOTICE"
            tar.addfile(member)
        self.assertEqual(wrong(lambda tar: None), [])
        for f in ("LICENSE", musl):  # beside the directory, where the publisher does not take it from
            self.assertEqual(wrong(lambda tar: tar.add(root / f, f), f), [f])
            self.assertEqual(wrong(lambda tar: tar.add(root / f, f"other/{f}"), f), [f])
        self.assertEqual(wrong(lambda tar: tar.addfile(tarfile.TarInfo("leap/LICENSE"))), ["LICENSE"])  # a second, empty one
        self.assertEqual(wrong(lambda tar: tar.add(root / musl, f"leap/{musl}")), [musl])
        self.assertEqual(wrong(link), ["LICENSE"])

        def empty(path: str, kind: bytes) -> Callable[[tarfile.TarFile], None]:
            member = tarfile.TarInfo(path)
            member.type = kind
            return lambda tar: tar.addfile(member)
        self.assertEqual(wrong(empty("leap/LICENSE/", tarfile.DIRTYPE)), ["LICENSE"])  # a directory in the file's place
        self.assertEqual(wrong(empty("leap/bin/leantar", tarfile.DIRTYPE)), ["bin/leantar"])
        self.assertEqual(wrong(empty("leap/third-party/", tarfile.DIRTYPE)), [])
        for path in ("./leap/LICENSE", "leap//LICENSE", "leap/bin/../LICENSE", "leap/./LICENSE"):
            self.assertEqual(wrong(empty(path, tarfile.REGTYPE)), ["LICENSE"], path)
        self.assertEqual(wrong(link, "LICENSE"), ["LICENSE"])

    def test_an_archive_is_read_once_and_forwards(self) -> None:
        """Whatever the order of its files: each step back in a compressed archive reads all before it again."""
        root = self.t / "root"
        whole = license_files(root)
        for binary in licenses.BINARIES:
            (root / binary).parent.mkdir(parents=True, exist_ok=True)
            (root / binary).write_bytes(b"ELF")
        packed = io.BytesIO()
        with tarfile.open(fileobj=packed, mode="w") as tar:
            for f in sorted([*whole, *licenses.BINARIES], reverse=True):
                tar.add(root / f, f"leap/{f}")
        read: list[int] = []

        class Archive(io.BytesIO):
            def read(self, size: int | None = -1) -> bytes:
                read.append(self.tell())
                return super().read(size)
        with tarfile.open(fileobj=Archive(packed.getvalue())) as tar:
            tar.getmembers()  # the publisher has looked for others already
            read.clear()
            self.assertEqual(licenses.wrong(tar, "leap", whole, {}), [])
        self.assertEqual(read, sorted(read))
        self.assertGreaterEqual(len(read), len(whole))


    def test_a_kit_has_the_texts_of_its_commit(self) -> None:
        kit, packed = self.t / "kit", self.t / "kit.tar.zst"
        commit = kit_files(kit, "one")
        self.assertEqual(set(commit), {"third-party/README.md", "third-party/GPL-3.0.txt", "third-party/libuv/LICENSE", "third-party/libuv/LICENSE-tree.h"})

        def wrong() -> list[str]:
            pack_kit(kit, packed)
            return licenses.kit_wrong(packed, commit)
        self.assertEqual(wrong(), [])
        for f in ("LICENSES", "third-party/README.md", "third-party/libuv/LICENSE-tree.h"):
            for text in (None, "") if f == "LICENSES" else (None, "", "other"):  # stock's own is not the commit's to know
                with self.subTest(f, text=text):
                    (kit / f).unlink()
                    if text is not None:
                        (kit / f).write_text(text)
                    self.assertEqual(wrong(), [f])
                    kit_files(kit, "one")
        (kit / "third-party/more.txt").write_text("not the commit's")
        self.assertEqual(wrong(), ["third-party/more.txt"])
        (kit / "third-party/more.txt").unlink()
        self.assertEqual(wrong(), [])
        whole = packed.read_bytes()
        for cut in (whole[:-20], whole[:10], b"", b"no archive"):
            packed.write_bytes(cut)
            self.assertEqual(licenses.kit_wrong(packed, commit), ["all, as kit.tar.zst is no whole archive"])


if __name__ == "__main__":
    unittest.main()
