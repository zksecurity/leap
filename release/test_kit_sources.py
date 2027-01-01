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
        self.tables(libraries="# columns\n"
                    + "".join(f"{digest(data)}\tlinux-x86_64\t{f}\t{'..4.37' if f == 'lib/libgmp.a' else '-'}\n" for f, data in gnu.items())
                    + f"-> libgcc_s.so.1\tlinux-x86_64\tlib/libgcc_s.so\t-\n{digest(b'arm')}\tlinux-aarch64\tlib/libgmp.a\t..4.37\n"
                    + f"{digest(b'mac36')}\tdarwin-aarch64\tlib/libgmp.a\t4.36\n"
                    + f"{digest(b'mac37')}\tdarwin-aarch64\tlib/libgmp.a\t4.37\n")
        kit, packed = self.t / "kit", self.t / "kit.tar.zst"

        def wrong(platform: str = "linux-x86_64", patch: str = "4.37.1") -> list[str]:
            pack_kit(kit, packed)
            return kit_sources.wrong(packed, platform, patch)
        for f, data in {**gnu, "lib/libLLVM.so": b"any", "lib/clang/19/lib/clang_rt.crtbegin.o": b"LLVM's"}.items():
            (kit / f).parent.mkdir(parents=True, exist_ok=True)
            (kit / f).write_bytes(data)
        alias = kit / "lib/libgcc_s.so"
        alias.symlink_to("libgcc_s.so.1")
        self.assertEqual(wrong(), [])
        self.assertEqual(kit_sources.wrong(packed, "linux-aarch64", "4.37.1"), sorted([*gnu, "lib/libgcc_s.so"]))
        # 4.38+ kits must not carry libgmp.a; 4.37 kits must carry it.
        for patch in ("4.38.0-rc2", "4.38.0"):
            self.assertEqual(kit_sources.wrong(packed, "linux-x86_64", patch), ["lib/libgmp.a"])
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
        for patch in ("4.38.0-rc2", "4.38.0"):
            self.assertEqual(kit_sources.wrong(packed, "linux-x86_64", patch), [])

        # darwin-aarch64 has distinct libgmp.a builds in 4.36 vs 4.37, and no GNU libraries from 4.38 on.
        mac_kit, mac_packed = self.t / "mac/kit", self.t / "mac/kit.tar.zst"
        (mac_kit / "lib").mkdir(parents=True)
        (mac_kit / "lib/libLLVM.dylib").write_bytes(b"any")
        pack_kit(mac_kit, mac_packed)
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.36.0"), ["lib/libgmp.a"])
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.37.1"), ["lib/libgmp.a"])
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.38.0-rc2"), [])
        (mac_kit / "lib/libgmp.a").write_bytes(b"mac36")
        pack_kit(mac_kit, mac_packed)
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.36.0"), [])
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.37.0"), ["lib/libgmp.a"])
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.37.1"), ["lib/libgmp.a"])
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.38.0-rc2"), ["lib/libgmp.a"])
        (mac_kit / "lib/libgmp.a").write_bytes(b"mac37")
        pack_kit(mac_kit, mac_packed)
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.36.0"), ["lib/libgmp.a"])
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.37.0"), [])
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.37.1"), [])
        self.assertEqual(kit_sources.wrong(mac_packed, "darwin-aarch64", "4.38.0-rc2"), ["lib/libgmp.a"])

        # Overlapping rows for one platform, place, and version are refused.
        (kit_sources.TABLES / "libraries.tsv").write_text(
            f"{digest(b'mac36')}\tdarwin-aarch64\tlib/libgmp.a\t..4.37\n"
            f"{digest(b'mac37')}\tdarwin-aarch64\tlib/libgmp.a\t4.37\n"
        )
        with self.assertRaisesRegex(kit_sources.Refused, "twice"):
            kit_sources.libraries("darwin-aarch64", "4.37.0")

    def test_the_libraries_are_where_extracting_puts_them(self) -> None:
        self.tables(libraries=f"{digest(b'gmp')}\tlinux-x86_64\tlib/libgmp.a\t..4.37\n{digest(b'libc')}\tlinux-x86_64\tlib/glibc/libc.so\t-\n")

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
            return kit_sources.wrong(packed, "linux-x86_64", "4.37.1")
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
        libs = (kit_sources.TABLES / "libraries.tsv").read_text()
        self.tables(sources=whole, libraries=libs)
        table = kit_sources.TABLES / "sources.tsv"
        for platform in kit_sources.COMPONENTS:
            for patch in ("4.36.0", "4.37.1"):
                places = kit_sources.components_for(platform, [patch])
                recipes = [f"lean-{patch}/{f}" for f in kit_sources.recipes_for(platform)]
                self.assertEqual([s.place for s in kit_sources.rows(platform, [patch])], [*places, *recipes])
                for place in (*places, *recipes):
                    with self.subTest(platform, patch=patch, place=place):
                        table.write_text("".join(row for row in whole.splitlines(True) if f"\t{place}\t" not in row))
                        with self.assertRaisesRegex(kit_sources.Refused, f"lacks {place}"):
                            kit_sources.rows(platform, [patch])
                table.write_text(whole + whole.splitlines(True)[1])
                with self.assertRaisesRegex(kit_sources.Refused, "twice"):
                    kit_sources.rows(platform, [patch])
                table.write_text(whole)
            places38 = kit_sources.components_for(platform, ["4.38.0-rc2"])
            recipes38 = [f"lean-4.38.0-rc2/{f}" for f in kit_sources.recipes_for(platform)]
            self.assertEqual([s.place for s in kit_sources.rows(platform, ["4.38.0-rc2"])], [*places38, *recipes38])
        self.assertEqual(kit_sources.components_for("darwin-aarch64", ["4.36.0"]), ["gmp-6.3.0.tar.bz2", "homebrew/gmp-4.36.rb"])
        self.assertEqual(kit_sources.components_for("darwin-aarch64", ["4.37.0", "4.37.1"]), ["gmp-6.3.0.tar.bz2", "homebrew/gmp.rb"])
        self.assertEqual(kit_sources.components_for("darwin-aarch64", ["4.38.0-rc2"]), [])

    def test_archive_content_drops_gmp_from_lean_4_38(self) -> None:
        there, store = self.t / "there", self.t / "store"
        there.mkdir()
        src_rows: list[str] = []
        all_recipes = {f for p in kit_sources.COMPONENTS for f in kit_sources.recipes_for(p)}
        for place in sorted({p for ps in kit_sources.COMPONENTS.values() for p in ps}
                            | {f"lean-{v}/{f}" for v in ("4.36.0", "4.37.1", "4.38.0-rc2") for f in all_recipes}):
            f = there / str(len(src_rows))
            f.write_bytes(f"original {place}\n".encode())
            src_rows.append(f"{digest(f.read_bytes())}\t{place}\t{f.as_uri()}\n")
        libs = (kit_sources.TABLES / "libraries.tsv").read_text()
        self.tables(sources="# columns\n" + "".join(src_rows), libraries=libs)
        for platform in kit_sources.COMPONENTS:
            for patch, has_gmp in (("4.36.0", True), ("4.37.1", True), ("4.38.0-rc2", False)):
                with self.subTest(platform=platform, patch=patch):
                    to = self.t / f"sources-{platform}-{patch}.tar"
                    kit_sources.pack(kit_sources.rows(platform, [patch]), store, to, 1797989055)
                    prefix = to.name.removesuffix(".tar") + "/"
                    with tarfile.open(to) as archive:
                        names = {n.removeprefix(prefix) for n in archive.getnames()}
                    expected_components = kit_sources.components_for(platform, [patch])
                    expected_recipes = [f"lean-{patch}/{f}" for f in kit_sources.recipes_for(platform)]
                    self.assertEqual(names, {"README.md", "libraries.tsv", "sources.tsv", *expected_components, *expected_recipes})
                    if has_gmp:
                        self.assertIn("gmp-6.3.0.tar.bz2", names)
                    else:
                        self.assertTrue(names.isdisjoint(kit_sources.GMP_COMPONENTS))

    def test_the_checkout_has_the_sources_of_each_lean_version_it_builds(self) -> None:
        root = kit_sources.TABLES.parents[1]
        patches = [row.split("\t")[0] for row in (root / "leap/lean-meta/lean-patches.tsv").read_text().splitlines() if not row.startswith("#")]
        source_patches = sorted({place.split("/", 1)[0].removeprefix("lean-") for _, place, _ in kit_sources.table("sources.tsv") if place.startswith("lean-")})
        old_minors = [b.removeprefix("lean-") for b in (root / "release/old-branches.txt").read_text().split()]
        for minor in old_minors:
            self.assertTrue(any(kit_sources.minor_version(p) == kit_sources.minor_version(minor) for p in source_patches),
                            f"release/kit-sources/sources.tsv lacks any recipe for maintained line {minor}")
        for platform in kit_sources.COMPONENTS:
            kit_sources.rows(platform, patches)
            for patch in source_patches:
                kit_sources.rows(platform, [patch])
            all_libs = [(what, place, versions) for what, of, place, versions in kit_sources.table("libraries.tsv") if of == platform]
            expected_places = 1 if platform.startswith("darwin-") else 22
            self.assertEqual(len({place for _, place, _ in all_libs}), expected_places)
            self.assertTrue(all(kit_sources.GNU.fullmatch(place) for _, place, _ in all_libs))
            for patch in source_patches:
                active = kit_sources.libraries(platform, patch)
                expected = expected_places if kit_sources.minor_version(patch) <= (4, 37) else expected_places - 1
                self.assertEqual(len(active), expected, f"{platform} {patch}")
        self.assertNotEqual(
            kit_sources.libraries("darwin-aarch64", "4.36.0")["lib/libgmp.a"],
            kit_sources.libraries("darwin-aarch64", "4.37.0")["lib/libgmp.a"],
        )
        for row in kit_sources.table("libraries.tsv"):
            self.assertRegex("\t".join(row), r"^([0-9a-f]{64}|-> [^\t/]+)\t(linux|darwin)-\w+\tlib/[^\t]+\t(-|\d+\.\d+|(\d+\.\d+)?\.\.\d+\.\d+)$")
        for row in kit_sources.table("sources.tsv"):
            self.assertRegex("\t".join(row), r"^[0-9a-f]{64}\t[^/\t][^\t]*\thttps://[^\t]+$")


if __name__ == "__main__":
    unittest.main()
