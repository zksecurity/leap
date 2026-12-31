"""python3 -m unittest test_licenses, in release/: licenses.py against a small graph of crates."""
from __future__ import annotations

from collections.abc import Callable
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import tomllib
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
                             (self.package("silent", None, "LICENSE"), "silent 1.0.0 names no license"),
                             (self.package("fork", "MIT", "LICENSE", source="git+https://example.org/fork"), "not from crates.io")):
            with self.subTest(package["name"]), self.assertRaisesRegex(licenses.Refused, why):
                licenses.crates({"leap": [package]}, self.t / "crates")

    def test_a_refusal_names_every_crate(self) -> None:
        packages = [self.package("bare", "MIT"), self.package("good", "MIT", "LICENSE"), self.package("silent", None)]
        with self.assertRaisesRegex(licenses.Refused, "^bare 1.0.0 has no license text; silent 1.0.0 names no license$"):
            licenses.crates({"leap": packages}, self.t / "crates")
        self.assertFalse((self.t / "crates").exists())

    def test_a_text_that_a_package_leaves_out_is_from_its_commit(self) -> None:
        for name, commit in (("one", "a" * 40), ("other", "b" * 40)):
            directory = self.t / "left_out" / f"some-repository-{commit}"
            directory.mkdir(parents=True)
            (directory / "MIT_license").write_text(name)
        crate = self.package("left-out", "MIT")
        made_of = Path(crate["manifest_path"]).parent / ".cargo_vcs_info.json"
        for commit, text in (("a" * 40, "one"), ("b" * 40, "other")):
            made_of.write_text(json.dumps({"git": {"sha1": commit}}))
            licenses.crates({"leap": [crate]}, self.t / "crates", self.t / "left_out")
            self.assertEqual((self.t / "crates/left-out-1.0.0/MIT_license").read_text(), text)
        made_of.write_text(json.dumps({"git": {"sha1": "c" * 40}}))
        with self.assertRaisesRegex(licenses.Refused, "no license text"):
            licenses.crates({"leap": [crate]}, self.t / "crates", self.t / "left_out")

    def test_a_left_out_text_is_a_license_file(self) -> None:
        crate = self.package("left-out", "MIT")
        (Path(crate["manifest_path"]).parent / ".cargo_vcs_info.json").write_text(json.dumps({"git": {"sha1": "a" * 40}}))
        directory = self.t / "left_out" / f"some-repository-{'a' * 40}"
        (directory / "LICENSE").mkdir(parents=True)
        for name in ("README.md", "missing-license.md", "LICENSE.todo", "no-LICENSE"):
            (directory / name).write_text("TODO")
        with self.assertRaisesRegex(licenses.Refused, "left-out 1.0.0 has no license text"):
            licenses.crates({"leap": [crate]}, self.t / "crates", self.t / "left_out")
        for name in ("MIT_license", "APACHE_license", "COPYING"):
            (directory / name).write_text(name)
        licenses.crates({"leap": [crate]}, self.t / "crates", self.t / "left_out")
        self.assertEqual(sorted(f.name for f in (self.t / "crates/left-out-1.0.0").iterdir()), ["APACHE_license", "COPYING", "MIT_license"])

    def test_a_version_from_two_sources_stops_the_release(self) -> None:
        published, patched = self.package("halo2", None, "COPYING"), self.package("halo2", "MIT", "LICENSE", source=f"git+https://github.com/zcash/halo2?rev=x#{'e' * 40}")
        for first, second in ((published, patched), (patched, published)):
            with self.subTest(first["source"]), self.assertRaisesRegex(licenses.Refused, "halo2 1.0.0 is from two sources"):
                licenses.crates({"leap": [first], "leap-claim-verifier": [second]}, self.t / "crates")
        self.assertEqual(licenses.merged([[patched], [patched]]), [patched])

    def test_a_crate_of_a_repository_has_its_text_or_the_repository_s(self) -> None:
        checkout = self.t / "registry"
        (checkout / ".git").mkdir(parents=True)
        (checkout / "LICENSE-MIT").write_text("the repository's")
        at = f"git+https://github.com/openvm-org/openvm.git?tag=v2.1.0#{'d' * 40}"
        rows = licenses.crates({"verifier": [self.package("plain", "MIT", source=at), self.package("own", "MIT", "LICENSE", source=at)]}, self.t / "crates")
        self.assertEqual((self.t / "crates/plain-1.0.0/LICENSE-MIT").read_text(), "the repository's")
        self.assertEqual([f.name for f in (self.t / "crates/own-1.0.0").iterdir()], ["LICENSE"])
        self.assertTrue(all(row.endswith(f"| https://github.com/openvm-org/openvm/tree/{'d' * 40} |") for row in rows.splitlines()))

    def test_the_verifier_s_page_is_of_its_lock_file(self) -> None:
        here = Path(licenses.__file__).parent
        lock = tomllib.loads((here.parent / "leap/claim-verifier/Cargo.lock").read_text())
        locked = {(p["name"], p["version"]) for p in lock["package"]}
        rows = [tuple(line.split(" | ")[:2]) for line in (here / "verifier-licenses.md").read_text().split("|---|---|---|---|---|\n")[1].splitlines()]
        listed = {(name.removeprefix("| "), version) for name, version in rows}
        self.assertEqual(listed - locked, set(), "run verifier-licenses.py again")
        self.assertIn(("vlean-verify", "0.0.0"), listed)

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
            return licenses.wrong(tar, "leap", "linux-x86_64", inventory, commit)

    def test_an_archive_has_the_texts_of_its_build_and_commit(self) -> None:
        root = self.t / "root"
        for binary in licenses.binaries("linux-x86_64"):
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

    def test_only_linux_s_releases_have_a_claim_verifier(self) -> None:
        self.assertEqual(set(licenses.binaries("linux-aarch64")) - set(licenses.binaries("darwin-aarch64")), {"bin/leap-claim-verifier"})

    def test_only_one_file_in_the_release_directory_counts(self) -> None:
        root = self.t / "root"
        whole = license_files(root)
        for binary in licenses.binaries("linux-x86_64"):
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
                return licenses.wrong(tar, "leap", "linux-x86_64", whole, {})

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
        for binary in licenses.binaries("linux-x86_64"):
            (root / binary).parent.mkdir(parents=True, exist_ok=True)
            (root / binary).write_bytes(b"ELF")
        packed = io.BytesIO()
        with tarfile.open(fileobj=packed, mode="w") as tar:
            for f in sorted([*whole, *licenses.binaries("linux-x86_64")], reverse=True):
                tar.add(root / f, f"leap/{f}")
        read: list[int] = []

        class Archive(io.BytesIO):
            def read(self, size: int | None = -1) -> bytes:
                read.append(self.tell())
                return super().read(size)
        with tarfile.open(fileobj=Archive(packed.getvalue())) as tar:
            tar.getmembers()  # the publisher has looked for others already
            read.clear()
            self.assertEqual(licenses.wrong(tar, "leap", "linux-x86_64", whole, {}), [])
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
