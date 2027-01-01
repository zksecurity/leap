"""python3 -m unittest test_bump_lean_version, in release/: unit tests for bump_lean_version.py."""
from __future__ import annotations

import hashlib
import io
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile
import unittest
from unittest import mock

import bump_lean_version as blv
import kit_sources


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class BumpLeanVersionTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.t = Path(tmp.name)
        self.repo = self.t / "repo"
        self.elan = self.t / "elan"
        self._init_fake_repo()

    def _init_fake_repo(self) -> None:
        r = self.repo
        r.mkdir()
        subprocess.run(["git", "-C", str(r), "init", "-q"], check=True)
        subprocess.run(["git", "-C", str(r), "config", "user.email", "test@example.com"], check=True)
        subprocess.run(["git", "-C", str(r), "config", "user.name", "Test"], check=True)

        for rel, content in [
            ("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.38.0-rc2\n"),
            ("bench/lsp/fixture/lean-toolchain", "leanprover/lean4:v4.38.0-rc2\n"),
            ("kernel/tests/fixtures/lean-toolchain", "leanprover/lean4:v4.38.0-rc1\n"),
        ]:
            p = r / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content)

        (r / "leap/lean-meta/lean-patches.tsv").write_text(
            "# comment\n4.38.0-rc2\t" + "a" * 40 + "\t0x40100010\n"
        )
        (r / "bench/gate").mkdir(parents=True, exist_ok=True)
        shutil.copy(blv.REPO / "bench/gate/lean-patches.py", r / "bench/gate/lean-patches.py")
        (r / "bench/gate/lean-drift.py").write_text("import sys\n")

        sysroot = r / "leap/lean-sysroot/include/lean"
        sysroot.mkdir(parents=True, exist_ok=True)
        for h in blv.SYSROOT_HEADERS:
            (sysroot / h).write_text(f"/* old {h} */\n")

        lt = r / "release/leantar/0.1.21"
        lt.mkdir(parents=True, exist_ok=True)
        (lt / "Cargo.toml").write_text('[package]\nname = "leantar"\nversion = "0.1.21"\n')
        (lt / "Cargo.lock").write_text("version = 3\n")

        ks = r / "release/kit-sources"
        ks.mkdir(parents=True, exist_ok=True)
        (ks / "README.md").write_text("Sources.\n")
        (ks / "libraries.tsv").write_text(
            "# SHA-256\tplatform\tplace\tuntil\n"
            f"{sha256(b'libc')}\tlinux-x86_64\tlib/glibc/libc.so\t-\n"
            f"{sha256(b'gmp')}\tlinux-x86_64\tlib/libgmp.a\t4.37\n"
            f"{sha256(b'gcc')}\tlinux-x86_64\tlib/libgcc_s.so.1\t-\n"
            "-> libgcc_s.so.1\tlinux-x86_64\tlib/libgcc_s.so\t-\n"
        )
        base_places = sorted({p for ps in kit_sources.COMPONENTS.values() for p in ps})
        rows = ["# SHA-256\tplace\taddress\n"]
        for p in base_places:
            rows.append(f"{sha256(p.encode())}\t{p}\thttps://example.invalid/{p}\n")
        (ks / "sources.tsv").write_text("".join(rows))

        subprocess.run(["git", "-C", str(r), "add", "."], check=True)
        subprocess.run(["git", "-C", str(r), "commit", "-q", "-m", "init"], check=True)

    def _git_status(self) -> str:
        return subprocess.run(
            ["git", "-C", str(self.repo), "status", "--porcelain"],
            check=True,
            stdout=subprocess.PIPE,
            text=True,
        ).stdout.strip()

    def _make_fake_stock(
        self,
        version: str,
        githash: str = "b" * 40,
        openssl: str = "0x40100010",
        leantar_ver: str = "0.1.21",
        extra_gnu: dict[str, bytes] | None = None,
    ) -> Path:
        tc = self.elan / "toolchains" / f"leanprover--lean4---v{version}"
        (tc / "bin").mkdir(parents=True, exist_ok=True)
        (tc / "include/lean").mkdir(parents=True, exist_ok=True)
        (tc / "lib/glibc").mkdir(parents=True, exist_ok=True)
        (tc / "src/lean").mkdir(parents=True, exist_ok=True)

        lean = tc / "bin/lean"
        lean.write_text(
            "#!/usr/bin/env bash\n"
            f'if [ "$1" = "--githash" ]; then echo "{githash}"; exit 0; fi\n'
            f'if [ "$1" = "--stdin" ]; then cat >/dev/null; echo "{openssl}"; exit 0; fi\n'
            "exit 1\n"
        )
        lean.chmod(lean.stat().st_mode | stat.S_IXUSR)

        leantar = tc / "bin/leantar"
        leantar.write_text(f"#!/usr/bin/env bash\necho 'leantar {leantar_ver}'\n")
        leantar.chmod(leantar.stat().st_mode | stat.S_IXUSR)

        special = version.split("-", 1)[1] if "-" in version else ""
        for h in blv.SYSROOT_HEADERS:
            if h == "version.h":
                (tc / "include/lean/version.h").write_text(
                    f'#define LEAN_VERSION_IS_RELEASE 1\n'
                    f'#define LEAN_SPECIAL_VERSION_DESC "{special}"\n'
                    f'#define LEAN_VERSION_STRING "{version}"\n'
                )
            else:
                (tc / "include/lean" / h).write_text(f"/* old {h} */\n")

        (tc / "lib/glibc/libc.so").write_bytes(b"libc")
        (tc / "lib/libgcc_s.so.1").write_bytes(b"gcc")
        (tc / "lib/libgcc_s.so").unlink(missing_ok=True)
        (tc / "lib/libgcc_s.so").symlink_to("libgcc_s.so.1")
        for rel, data in (extra_gnu or {}).items():
            p = tc / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        return tc

    def test_bump_updates_toolchains_patches_headers_and_sources(self) -> None:
        self._make_fake_stock("4.38.0-rc2", githash="a" * 40)
        self._make_fake_stock("4.38.0")
        fake_fetch = lambda url: f"recipe:{url}\n".encode()
        with (
            mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}),
            mock.patch.object(blv, "host_platform", return_value="linux-x86_64"),
            mock.patch.object(blv, "fetch_recipe", side_effect=fake_fetch),
        ):
            rc = blv.main(["--repo", str(self.repo), "bump", "4.38.0"])
        self.assertEqual(rc, 0)
        self.assertEqual((self.repo / "leap/lean-meta/lean-toolchain").read_text(), "leanprover/lean4:v4.38.0\n")
        self.assertEqual((self.repo / "bench/lsp/fixture/lean-toolchain").read_text(), "leanprover/lean4:v4.38.0\n")
        self.assertEqual((self.repo / "kernel/tests/fixtures/lean-toolchain").read_text(), "leanprover/lean4:v4.38.0-rc1\n")
        self.assertIn(f"4.38.0\t{'b' * 40}\t0x40100010\n", (self.repo / "leap/lean-meta/lean-patches.tsv").read_text())
        self.assertIn('LEAN_VERSION_STRING "4.38.0"', (self.repo / "leap/lean-sysroot/include/lean/version.h").read_text())
        sources = (self.repo / "release/kit-sources/sources.tsv").read_text()
        for rel in blv.RECIPE_PATHS:
            url = f"{blv.RECIPE_BASE_URL}/v4.38.0/{rel}"
            self.assertIn(f"{sha256(fake_fetch(url))}\tlean-4.38.0/{rel}\t{url}\n", sources)

    def test_failed_fetch_leaves_checkout_clean_and_retry_succeeds(self) -> None:
        self._make_fake_stock("4.38.0-rc2", githash="a" * 40)
        self._make_fake_stock("4.38.0")
        calls = 0

        def flaky_fetch(url: str) -> bytes:
            nonlocal calls
            calls += 1
            if calls == 3:
                raise OSError("network timeout")
            return f"recipe:{url}\n".encode()

        with (
            mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}),
            mock.patch.object(blv, "host_platform", return_value="linux-x86_64"),
            mock.patch.object(blv, "fetch_recipe", side_effect=flaky_fetch),
        ):
            rc = blv.main(["--repo", str(self.repo), "bump", "4.38.0"])
        self.assertEqual(rc, 1)
        # Zero files changed after failed fetch.
        self.assertEqual(self._git_status(), "")
        self.assertEqual((self.repo / "leap/lean-meta/lean-toolchain").read_text(), "leanprover/lean4:v4.38.0-rc2\n")

        # Retrying with working fetch now succeeds cleanly.
        with (
            mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}),
            mock.patch.object(blv, "host_platform", return_value="linux-x86_64"),
            mock.patch.object(blv, "fetch_recipe", side_effect=lambda url: f"recipe:{url}\n".encode()),
        ):
            rc2 = blv.main(["--repo", str(self.repo), "bump", "4.38.0"])
        self.assertEqual(rc2, 0)
        self.assertEqual((self.repo / "leap/lean-meta/lean-toolchain").read_text(), "leanprover/lean4:v4.38.0\n")

    def test_refuses_dirty_target_file_before_writing(self) -> None:
        self._make_fake_stock("4.38.0-rc2", githash="a" * 40)
        self._make_fake_stock("4.38.0")
        sources_p = self.repo / "release/kit-sources/sources.tsv"
        orig = sources_p.read_text()
        sources_p.write_text(orig + "# local edit\n")
        with (
            mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}),
            mock.patch.object(blv, "host_platform", return_value="linux-x86_64"),
            mock.patch.object(blv, "fetch_recipe", side_effect=lambda url: f"recipe:{url}\n".encode()),
        ):
            rc = blv.main(["--repo", str(self.repo), "bump", "4.38.0"])
        self.assertEqual(rc, 1)
        # Local edit preserved; toolchains untouched.
        self.assertEqual(sources_p.read_text(), orig + "# local edit\n")
        self.assertEqual((self.repo / "leap/lean-meta/lean-toolchain").read_text(), "leanprover/lean4:v4.38.0-rc2\n")

    def test_version_scope_rejects_downgrade_same_stable_patch_and_other_minor(self) -> None:
        # From 4.38.0-rc2: rc1, rc2, 4.38.1, 4.39.0 must all be refused without touching files.
        for bad in ("4.38.0-rc1", "4.38.0-rc2", "4.38.1", "4.39.0", "4.38.0-beta1"):
            with self.subTest(bad=bad), mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}):
                rc = blv.main(["--repo", str(self.repo), "bump", bad])
            self.assertEqual(rc, 1)
            self.assertEqual(self._git_status(), "")

        # Numeric RC comparison: rc2 -> rc10 is valid; rc10 -> rc3 is refused.
        self.assertEqual(blv.validate_rc_advance("4.38.0-rc2", "4.38.0-rc10"), (4, 38, 0))
        self.assertEqual(blv.validate_rc_advance("4.38.0-rc2", "4.38.0"), (4, 38, 0))
        with self.assertRaises(blv.Refused):
            blv.validate_rc_advance("4.38.0-rc10", "4.38.0-rc3")

        # Stable base (e.g. 4.37.0 -> 4.37.1) is refused before touching any file.
        with self.assertRaises(blv.Refused):
            blv.validate_rc_advance("4.37.0", "4.37.1")

        # Multi-row lean-patches.tsv is refused before touching any file.
        self._make_fake_stock("4.38.0-rc2", githash="a" * 40)
        self._make_fake_stock("4.38.0")
        (self.repo / "leap/lean-meta/lean-patches.tsv").write_text(
            f"# comment\n4.38.0-rc2\t{'a' * 40}\t0x40100010\n4.38.0\t{'b' * 40}\t0x40100010\n"
        )
        subprocess.run(["git", "-C", str(self.repo), "commit", "-q", "-am", "two rows"], check=True)
        with (
            mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}),
            mock.patch.object(blv, "host_platform", return_value="linux-x86_64"),
        ):
            rc = blv.main(["--repo", str(self.repo), "bump", "4.38.0"])
        self.assertEqual(rc, 1)
        self.assertEqual(self._git_status(), "")

    def test_bump_refuses_unexpected_gnu_library_or_missing_leantar(self) -> None:
        self._make_fake_stock("4.38.0", extra_gnu={"lib/libgmp.a": b"gmp"})
        with (
            mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}),
            mock.patch.object(blv, "host_platform", return_value="linux-x86_64"),
        ):
            rc = blv.main(["--repo", str(self.repo), "bump", "4.38.0"])
        self.assertEqual(rc, 1)
        self.assertEqual(self._git_status(), "")

        (self.elan / "toolchains/leanprover--lean4---v4.38.0/lib/libgmp.a").unlink()
        self._make_fake_stock("4.38.0", leantar_ver="0.1.99")
        with (
            mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}),
            mock.patch.object(blv, "host_platform", return_value="linux-x86_64"),
        ):
            rc = blv.main(["--repo", str(self.repo), "bump", "4.38.0"])
        self.assertEqual(rc, 1)
        self.assertEqual(self._git_status(), "")

    def test_lean_drift_writes_edits_and_exits_2_on_actual_drift(self) -> None:
        self._make_fake_stock("4.38.0-rc2", githash="a" * 40)
        self._make_fake_stock("4.38.0")
        (self.repo / "bench/gate/lean-drift.tsv").write_text(
            "# header\n"
            "v4.37.0\tv4.38.0-rc2\tunresolved\toverride:Array.mk\t-\t-\t6006f4f475f7\tverified\n"
        )
        (self.repo / "bench/gate/lean-drift.py").write_text(
            "import sys\n"
            "print('v4.38.0-rc2\\tv4.38.0\\tunresolved\\toverride:Array.mk\\t-\\t-\\t6006f4f475f7\\tTODO')\n"
            "print('v4.38.0-rc2\\tv4.38.0\\toverride\\tLean.Foo\\t1111\\t2222\\t3333\\tTODO')\n"
        )
        subprocess.run(["git", "-C", str(self.repo), "add", "."], check=True)
        subprocess.run(["git", "-C", str(self.repo), "commit", "-q", "-m", "drift setup"], check=True)
        with (
            mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}),
            mock.patch.object(blv, "host_platform", return_value="linux-x86_64"),
            mock.patch.object(blv, "fetch_recipe", side_effect=lambda url: f"recipe:{url}\n".encode()),
        ):
            rc = blv.main(["--repo", str(self.repo), "bump", "4.38.0"])
        self.assertEqual(rc, 2)
        self.assertEqual((self.repo / "leap/lean-meta/lean-toolchain").read_text(), "leanprover/lean4:v4.38.0\n")
        tsv = (self.repo / "bench/gate/lean-drift.tsv").read_text()
        self.assertIn("v4.38.0-rc2\tv4.38.0\tunresolved\toverride:Array.mk\t-\t-\t6006f4f475f7\tverified\n", tsv)
        self.assertNotIn("Lean.Foo", tsv)

    def test_tables_replaces_symlinks_without_clobbering_previous_version(self) -> None:
        # Checkout at 4.38.0 where 4.38.0 tables initially symlink to 4.38.0-rc2.
        (self.repo / "leap/lean-meta/lean-toolchain").write_text("leanprover/lean4:v4.38.0\n")
        self._make_fake_stock("4.38.0")
        tset = self.t / "set"
        tset.mkdir()
        (tset / "modules.txt").write_text("Init\n")
        fake_elab = self.t / "leap-elab"
        fake_elab.write_text(
            "#!/usr/bin/env bash\n"
            'echo "new_loader_sym" > "$4"\n'
            'echo "new_abi_sym"\n'
        )
        fake_elab.chmod(fake_elab.stat().st_mode | stat.S_IXUSR)

        abi_dir = self.repo / "release/executable-abi"
        loaders_dir = self.repo / "release/executable-loaders"
        abi_dir.mkdir(parents=True, exist_ok=True)
        loaders_dir.mkdir(parents=True, exist_ok=True)

        old_abi = abi_dir / "leanprover--lean4---v4.38.0-rc2.tsv"
        old_loaders = loaders_dir / "leanprover--lean4---v4.38.0-rc2.tsv"
        old_abi.write_text("old_abi_sym\n")
        old_loaders.write_text("old_loader_sym\n")

        new_abi = abi_dir / "leanprover--lean4---v4.38.0.tsv"
        new_loaders = loaders_dir / "leanprover--lean4---v4.38.0.tsv"
        new_abi.symlink_to(old_abi.name)
        new_loaders.symlink_to(old_loaders.name)

        buf = io.StringIO()
        with mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)}), mock.patch("sys.stdout", buf):
            rc = blv.main(["--repo", str(self.repo), "tables", str(tset), str(fake_elab)])
        self.assertEqual(rc, 0)
        self.assertFalse(new_abi.is_symlink())
        self.assertFalse(new_loaders.is_symlink())
        self.assertEqual(old_abi.read_text(), "old_abi_sym\n")
        self.assertEqual(old_loaders.read_text(), "old_loader_sym\n")
        self.assertEqual(new_abi.read_text(), "new_abi_sym\n")
        self.assertEqual(new_loaders.read_text(), "new_loader_sym\n")
        out = buf.getvalue()
        self.assertIn("executable-abi: differs from leanprover--lean4---v4.38.0-rc2.tsv", out)
        self.assertIn("executable-loaders: differs from leanprover--lean4---v4.38.0-rc2.tsv", out)


if __name__ == "__main__":
    unittest.main()
