"""python3 -m unittest test_kit_sources, in release/: kit_sources.py with tables of its own, and the checkout's tables."""
from __future__ import annotations

import hashlib
import io
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest import mock

import kit_sources
from test_licenses import pack_kit


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class KitSources(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.t = Path(tmp.name)

    def tables(self, **files: str) -> None:
        d = self.t / "tables"
        d.mkdir()
        for name, text in {"README": "Sources.\n", **files}.items():
            (d / f"{name}.{'md' if name == 'README' else 'tsv'}").write_text(text)
        patched = mock.patch.object(kit_sources, "TABLES", d)
        patched.start()
        self.addCleanup(patched.stop)

    def test_only_a_kit_with_the_libraries_of_the_table_has_its_source(self) -> None:
        gnu = {"lib/crt1.o": b"crt1", "lib/glibc/libc.so": b"libc", "lib/libgmp.a": b"gmp", "lib/libgcc_s.so.1": b"gcc"}
        self.tables(libraries="# columns\n" + "".join(f"{digest(data)}\tlinux-x86_64\t{f}\n" for f, data in gnu.items())
                    + f"-> libgcc_s.so.1\tlinux-x86_64\tlib/libgcc_s.so\n{digest(b'arm')}\tlinux-aarch64\tlib/libgmp.a\n")
        kit, packed = self.t / "kit", self.t / "kit.tar.zst"

        def wrong() -> list[str]:
            pack_kit(kit, packed)
            return kit_sources.wrong(packed, "linux-x86_64")
        for f, data in {**gnu, "lib/libLLVM.so": b"any", "lib/clang/19/lib/clang_rt.crtbegin.o": b"LLVM's"}.items():
            (kit / f).parent.mkdir(parents=True, exist_ok=True)
            (kit / f).write_bytes(data)
        alias = kit / "lib/libgcc_s.so"
        alias.symlink_to("libgcc_s.so.1")
        self.assertEqual(wrong(), [])
        self.assertEqual(kit_sources.wrong(packed, "linux-aarch64"), sorted([*gnu, "lib/libgcc_s.so"]))
        for f in ("lib/libatomic.so.1", "lib/libgcc.a", "lib/glibc/libnew.so", "lib/crtbeginS.o"):  # one more
            (kit / f).write_bytes(b"new")
            self.assertEqual(wrong(), [f])
            (kit / f).unlink()
            (kit / f).symlink_to("libLLVM.so")
            self.assertEqual(wrong(), [f])
            (kit / f).unlink()
        alias.unlink()
        self.assertEqual(wrong(), ["lib/libgcc_s.so"])
        alias.symlink_to("libLLVM.so")
        self.assertEqual(wrong(), ["lib/libgcc_s.so"])
        alias.unlink()
        alias.write_bytes(b"gcc")
        self.assertEqual(wrong(), ["lib/libgcc_s.so"])
        alias.unlink()
        alias.symlink_to("libgcc_s.so.1")
        (kit / "lib/libgmp.a").write_bytes(b"another gmp")
        self.assertEqual(wrong(), ["lib/libgmp.a"])
        (kit / "lib/libgmp.a").unlink()
        self.assertEqual(wrong(), ["lib/libgmp.a"])

    def test_the_libraries_are_where_extracting_puts_them(self) -> None:
        self.tables(libraries=f"{digest(b'gmp')}\tlinux-x86_64\tlib/libgmp.a\n{digest(b'libc')}\tlinux-x86_64\tlib/glibc/libc.so\n")

        def wrong(*entries: tuple[str, bytes, bytes | str]) -> list[str]:
            """Of a kit with ENTRIES: name, tar's type, and the content or what it links to."""
            plain = io.BytesIO()
            with tarfile.open(fileobj=plain, mode="w") as archive:
                for name, kind, what in entries:
                    member = tarfile.TarInfo(name)
                    member.type = kind
                    if isinstance(what, str):
                        member.linkname = what
                    else:
                        member.size = len(what)
                    archive.addfile(member, io.BytesIO(what) if isinstance(what, bytes) else None)
            packed = self.t / "kit.tar.zst"
            packed.write_bytes(subprocess.run(["zstd", "-qc"], input=plain.getvalue(), stdout=subprocess.PIPE, check=True).stdout)
            return kit_sources.wrong(packed, "linux-x86_64")
        gmp, libc = ("kit/lib/libgmp.a", tarfile.REGTYPE, b"gmp"), ("kit/lib/glibc/libc.so", tarfile.REGTYPE, b"libc")
        dirs = [("kit", tarfile.DIRTYPE, b""), ("kit/lib", tarfile.DIRTYPE, b""), ("kit/lib/glibc", tarfile.DIRTYPE, b"")]
        self.assertEqual(wrong(*dirs, gmp, libc), [])
        self.assertEqual(wrong(("./kit/lib//libgmp.a", tarfile.REGTYPE, b"gmp"), libc), [])
        self.assertEqual(wrong(("lib/libgmp.a", tarfile.REGTYPE, b"gmp"), libc), ["lib/libgmp.a"])  # not in the kit
        for name in ("kit/lib/libgmp.a", "kit/./lib/libgmp.a", "kit/bin/../lib/libgmp.a"):
            for kind, what in ((tarfile.REGTYPE, b"gmp"), (tarfile.REGTYPE, b"other"), (tarfile.SYMTYPE, "libother.a"), (tarfile.LNKTYPE, "kit/lib/libother.a"), (tarfile.DIRTYPE, b"")):
                with self.subTest(name, kind=kind):
                    self.assertEqual(wrong(gmp, libc, (name, kind, what)), ["lib/libgmp.a"])
                    self.assertEqual(wrong((name, kind, what), gmp, libc), ["lib/libgmp.a"])
        self.assertEqual(wrong(gmp, libc, ("kit/lib/glibc", tarfile.SYMTYPE, "../other")), ["lib/glibc"])

    def test_the_archive_has_the_originals_and_is_the_same_each_time(self) -> None:
        there, store = self.t / "there", self.t / "store"
        there.write_bytes(b"an original")
        self.tables(libraries="", sources="")
        source = kit_sources.Source(digest(b"an original"), "gmp/gmp.tar", there.as_uri())

        def packed() -> bytes:
            to = self.t / "sources-1.tar"
            kit_sources.pack([source], store, to, 1797989055)
            return to.read_bytes()
        first = packed()
        with tarfile.open(self.t / "sources-1.tar") as archive:
            self.assertEqual(archive.getnames(), [f"sources-1/{f}" for f in ("README.md", "gmp/gmp.tar", "libraries.tsv", "sources.tsv")])
            inside = archive.extractfile("sources-1/gmp/gmp.tar")
            assert inside is not None
            self.assertEqual(inside.read(), b"an original")
        kept = store / source.sha256
        for changed in (b"an 0riginal", b"an orig", b""):  # what the store has is not believed
            kept.write_bytes(changed)
            self.assertEqual(packed(), first)
            self.assertEqual(kept.read_bytes(), b"an original")
        there.unlink()
        self.assertEqual(packed(), first)  # from the store
        there.write_bytes(b"something else")
        self.assertEqual(packed(), first)
        for spoiled in (True, False):
            if spoiled:
                kept.write_bytes(b"an 0riginal")
            else:
                kept.unlink()
            with self.assertRaisesRegex(kit_sources.Refused, "other bytes"):
                packed()

    def test_a_release_has_every_component(self) -> None:
        whole = (kit_sources.TABLES / "sources.tsv").read_text()
        self.tables(sources=whole)
        table = kit_sources.TABLES / "sources.tsv"
        for platform, places in kit_sources.COMPONENTS.items():
            recipes = [f"lean-4.37.1/{f}" for f in kit_sources.recipes_for(platform)]
            self.assertEqual([s.place for s in kit_sources.rows(platform, ["4.37.1"])], [*places, *recipes])
            for place in (*places, *recipes):
                with self.subTest(platform, place=place):
                    table.write_text("".join(row for row in whole.splitlines(True) if f"\t{place}\t" not in row))
                    with self.assertRaisesRegex(kit_sources.Refused, f"lacks {place}"):
                        kit_sources.rows(platform, ["4.37.1"])
            table.write_text(whole + whole.splitlines(True)[1])
            with self.assertRaisesRegex(kit_sources.Refused, "twice"):
                kit_sources.rows(platform, ["4.37.1"])
            table.write_text(whole)

    def test_the_checkout_has_the_sources_of_each_lean_version_it_builds(self) -> None:
        patches = [row.split("\t")[0] for row in (kit_sources.TABLES.parents[1] / "leap/lean-meta/lean-patches.tsv").read_text().splitlines() if not row.startswith("#")]
        for platform in kit_sources.COMPONENTS:
            kit_sources.rows(platform, patches)
            libraries = [(what, place) for what, of, place in kit_sources.table("libraries.tsv") if of == platform]
            expected = 1 if platform.startswith("darwin-") else 22
            self.assertEqual((len(libraries), len({place for _, place in libraries})), (expected, expected))
            self.assertTrue(all(kit_sources.GNU.fullmatch(place) for _, place in libraries))
        for row in kit_sources.table("libraries.tsv"):
            self.assertRegex("\t".join(row), r"^([0-9a-f]{64}|-> [^\t/]+)\t(linux|darwin)-\w+\tlib/[^\t]+$")
        for row in kit_sources.table("sources.tsv"):
            self.assertRegex("\t".join(row), r"^[0-9a-f]{64}\t[^/\t][^\t]*\thttps://[^\t]+$")


if __name__ == "__main__":
    unittest.main()
