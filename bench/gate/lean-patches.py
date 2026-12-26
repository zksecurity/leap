#!/usr/bin/env python3
"""lean-patches.py: validate leap/lean-meta/lean-patches.tsv and verify listed patch releases share Lean's code.

Checks:
1. Table format and consistency with leap/lean-meta/lean-toolchain:
   - First row matches lean-toolchain's base version.
   - All rows are strictly increasing patches on the same X.Y minor line.
   - Each row has a 40-char lowercase hex githash and a 0x-prefixed hex OpenSSL version number.
2. Stock toolchain verification (when the listed elan toolchains are installed):
   - Each installed patch's `lean --githash` matches its row.
   - For every non-base patch installed alongside the base patch:
     - `src/lean/` is byte-for-byte identical.
     - `lib/lean/` `.olean`, `.olean.server`, `.olean.private`, `.ilean`, and `.ir` files are byte-for-byte
       identical after masking `.olean` header bytes 7..80 (version + githash), except for explicitly listed
       and verified non-semantic exceptions below.
     - `bench/gate/lean-drift.py list <base> <patch>` reports zero drifting items.
   - If a listed toolchain is not installed on the current machine, prints a clear notice (or fails under
     `--require-installed`).
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
TOOLCHAIN_FILE = "leap/lean-meta/lean-toolchain"
PATCHES_FILE = "leap/lean-meta/lean-patches.tsv"

# Explicit, explained non-semantic exceptions where stock's prebuilt `.olean*` differs between patches of a line.
# Each entry maps relative path under `lib/lean/` to (reason, verifier_kind):
# - "version_string_only": every differing byte lies inside an ASCII occurrence of `<base>` vs `<patch>`.
STOCK_FILE_EXCEPTIONS: dict[str, tuple[str, str]] = {
    "Lean/Data/Json/FromToJson/Basic.olean.server": (
        "Verso docstring embeds a manual-reference URL containing Lean.versionString (e.g. doc/reference/4.37.0 vs 4.37.1; #756)",
        "version_string_only",
    ),
}


def read_blob(rev: str | None, rel: str) -> str | None:
    if rev is None:
        p = ROOT / rel
        return p.read_text() if p.is_file() else None
    r = subprocess.run(["git", "-C", str(ROOT), "show", f"{rev}:{rel}"], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def parse_patches(text: str, base_version: str) -> list[tuple[str, int, str, int]]:
    base_parts = base_version.split(".")
    if len(base_parts) != 3 or not all(p.isdigit() for p in base_parts):
        raise ValueError(f"{TOOLCHAIN_FILE}: invalid base Lean version {base_version!r}")
    major, minor = base_parts[0], base_parts[1]
    rows: list[tuple[str, int, str, int]] = []
    for lineno, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        cols = line.split("\t")
        if len(cols) != 3:
            raise ValueError(f"{PATCHES_FILE}:{lineno}: expected 3 tab-separated columns (version, githash, openssl_version)")
        ver, gh, ssl = cols
        if len(ver) >= 33:
            raise ValueError(f"{PATCHES_FILE}:{lineno}: Lean version {ver!r} exceeds 32-byte .olean header slot")
        vparts = ver.split(".")
        if len(vparts) != 3 or vparts[0] != major or vparts[1] != minor or not vparts[2].isdigit():
            raise ValueError(f"{PATCHES_FILE}:{lineno}: {ver!r} is not a patch on Lean line {major}.{minor}")
        patch = int(vparts[2])
        if not re.fullmatch(r"[0-9a-f]{40}", gh):
            raise ValueError(f"{PATCHES_FILE}:{lineno}: invalid 40-char hex githash {gh!r}")
        if not re.fullmatch(r"0x[0-9a-fA-F]+", ssl):
            raise ValueError(f"{PATCHES_FILE}:{lineno}: invalid hex openssl_version {ssl!r}")
        if rows and patch <= rows[-1][1]:
            raise ValueError(f"{PATCHES_FILE}:{lineno}: patch {ver} must be strictly newer than {rows[-1][0]}")
        rows.append((ver, patch, gh, int(ssl, 16)))
    if not rows:
        raise ValueError(f"{PATCHES_FILE}: no patch rows listed")
    if rows[0][0] != base_version:
        raise ValueError(f"{PATCHES_FILE}: first row {rows[0][0]} must match {TOOLCHAIN_FILE} ({base_version})")
    return rows


def elan_toolchain_dir(version: str) -> Path:
    elan_home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    return elan_home / "toolchains" / f"leanprover--lean4---v{version}"


def verify_version_string_only(ba: bytes, bb: bytes, ver_a: str, ver_b: str, start: int) -> bool:
    if len(ba) != len(bb):
        return False
    va, vb = ver_a.encode(), ver_b.encode()
    if len(va) != len(vb):
        return False
    # Replace every occurrence of va in ba[start:] where bb[start:] has vb at the same offset.
    a_mut = bytearray(ba[start:])
    b_slice = bb[start:]
    i = 0
    n = len(va)
    while True:
        pos = a_mut.find(va, i)
        if pos == -1:
            break
        if b_slice[pos:pos + n] == vb:
            a_mut[pos:pos + n] = vb
            i = pos + n
        else:
            i = pos + 1
    return bytes(a_mut) == b_slice


def compare_trees(base_ver: str, base_dir: Path, patch_ver: str, patch_dir: Path) -> list[str]:
    errors: list[str] = []
    # 1. src/lean byte-for-byte identity.
    src_a, src_b = base_dir / "src/lean", patch_dir / "src/lean"
    if not src_a.is_dir() or not src_b.is_dir():
        errors.append(f"missing src/lean in {src_a} or {src_b}")
    else:
        fa = {p.relative_to(src_a) for p in src_a.rglob("*") if p.is_file()}
        fb = {p.relative_to(src_b) for p in src_b.rglob("*") if p.is_file()}
        if fa != fb:
            errors.append(f"src/lean file sets differ between {base_ver} and {patch_ver}: only_base={len(fa - fb)}, only_patch={len(fb - fa)}")
        else:
            for rel in sorted(fa):
                if (src_a / rel).read_bytes() != (src_b / rel).read_bytes():
                    errors.append(f"src/lean/{rel} differs between {base_ver} and {patch_ver}")
                    if len(errors) >= 10:
                        return errors

    # 2. lib/lean comparison: every non-native file (.a/.so excluded), with .olean-magic header bytes 7..80 masked.
    lib_a, lib_b = base_dir / "lib/lean", patch_dir / "lib/lean"
    def is_native_lib(name: str) -> bool:
        return name.endswith((".a", ".so")) or ".so." in name

    def prebuilt(root: Path) -> set[Path]:
        return {
            p.relative_to(root)
            for p in root.rglob("*")
            if p.is_file() and not is_native_lib(p.name)
        }
    pa, pb = prebuilt(lib_a), prebuilt(lib_b)
    if pa != pb:
        errors.append(f"lib/lean prebuilt file sets differ between {base_ver} and {patch_ver}: only_base={len(pa - pb)}, only_patch={len(pb - pa)}")
    else:
        for rel in sorted(pa):
            rel_s = rel.as_posix()
            ba = (lib_a / rel).read_bytes()
            bb = (lib_b / rel).read_bytes()
            is_olean = len(ba) >= 88 and len(bb) >= 88 and ba[:5] == b"olean" and bb[:5] == b"olean"
            if is_olean:
                same = len(ba) == len(bb) and ba[:7] == bb[:7] and ba[80:] == bb[80:]
                body_start = 80
            else:
                same = ba == bb
                body_start = 0
            if same:
                continue
            exc = STOCK_FILE_EXCEPTIONS.get(rel_s)
            if exc is not None:
                reason, kind = exc
                if kind == "version_string_only" and verify_version_string_only(ba, bb, base_ver, patch_ver, body_start):
                    continue
                errors.append(f"lib/lean/{rel_s} exceeds documented exception ({reason}) between {base_ver} and {patch_ver}")
            else:
                errors.append(f"lib/lean/{rel_s} differs between {base_ver} and {patch_ver} (not in STOCK_FILE_EXCEPTIONS)")
            if len(errors) >= 10:
                return errors

    # 3. lean-drift.py list must find zero drifting items.
    drift = subprocess.run(
        [sys.executable, "-B", str(ROOT / "bench/gate/lean-drift.py"), "list", f"v{base_ver}", f"v{patch_ver}"],
        capture_output=True, text=True,
    )
    if drift.returncode != 0:
        errors.append(f"lean-drift.py list {base_ver} {patch_ver} failed: {drift.stderr.strip() or drift.stdout.strip()}")
    else:
        rows = [
            l for l in drift.stdout.splitlines()
            if l.strip() and not l.startswith("#") and not l.startswith("unresolved ")
        ]
        if rows:
            errors.append(f"lean-drift.py list {base_ver} {patch_ver} reported {len(rows)} drifting items (first: {rows[0]})")
    return errors


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="Validate leap/lean-meta/lean-patches.tsv")
    ap.add_argument("rev", nargs="?", default=None, help="Git revision to inspect (default: working tree)")
    ap.add_argument("--require-installed", action="store_true", help="Fail if any listed stock toolchain is not installed")
    args = ap.parse_args(argv)

    tc_text = read_blob(args.rev, TOOLCHAIN_FILE)
    if tc_text is None:
        print(f"lean-patches: missing {TOOLCHAIN_FILE}", file=sys.stderr)
        return 1
    tc = tc_text.strip()
    if not tc.startswith("leanprover/lean4:v"):
        print(f"lean-patches: unexpected {TOOLCHAIN_FILE}: {tc!r}", file=sys.stderr)
        return 1
    base_version = tc.removeprefix("leanprover/lean4:v")

    patches_text = read_blob(args.rev, PATCHES_FILE)
    if patches_text is None:
        # Older branches without lean-patches.tsv are a no-op.
        return 0
    try:
        rows = parse_patches(patches_text, base_version)
    except ValueError as e:
        print(f"lean-patches: {e}", file=sys.stderr)
        return 1

    # Verify githash for every installed toolchain and compare non-base patches against the base.
    installed: dict[str, Path] = {}
    missing: list[str] = []
    for ver, _, gh, _ in rows:
        tc_dir = elan_toolchain_dir(ver)
        lean_bin = tc_dir / "bin/lean"
        if not lean_bin.is_file():
            missing.append(ver)
            continue
        actual = subprocess.run([str(lean_bin), "--githash"], capture_output=True, text=True, check=True).stdout.strip()
        if actual != gh:
            print(f"lean-patches: {ver} githash mismatch: table has {gh}, installed {lean_bin} reports {actual}", file=sys.stderr)
            return 1
        installed[ver] = tc_dir

    if missing:
        msg = f"lean-patches: stock toolchain(s) not installed under elan for stock comparison: {', '.join(missing)}"
        if args.require_installed:
            print(msg, file=sys.stderr)
            return 1
        print(msg, file=sys.stderr)

    if base_version in installed:
        for ver, _, _, _ in rows[1:]:
            if ver not in installed:
                continue
            errs = compare_trees(base_version, installed[base_version], ver, installed[ver])
            if errs:
                for e in errs:
                    print(f"lean-patches: {e}", file=sys.stderr)
                return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
