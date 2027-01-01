#!/usr/bin/env python3
"""release/bump_lean_version.py: advance a leap checkout from a Lean release candidate to a later RC or final release.

Subcommands:
  bump NEW_VERSION
      Move this checkout from its current Lean release candidate `X.Y.Z-rcN` (in
      leap/lean-meta/lean-toolchain) to a newer numeric RC `X.Y.Z-rcM` (M > N) or the stable
      release `X.Y.Z` of the same X.Y.Z using the installed stock toolchain under ELAN_HOME.
      Prepares and validates every change before writing any file:
        1. Verify all tracked non-kernel lean-toolchain files, leap/lean-meta/lean-patches.tsv,
           stock metadata (--githash, Lean.openSSLVersion, version.h), release/leantar/<ver>/,
           and stock's GNU libraries against release/kit-sources/libraries.tsv.
        2. Fetch NEW_VERSION's upstream build recipes and validate the updated
           release/kit-sources/sources.tsv for all platforms.
        3. Check Lean-version drift against the prior RC with bench/gate/lean-drift.py, carrying
           forward only rows whose Lean and Rust digests are unchanged.
        4. Atomically write the updated files. Exits 2 after writing if any changed Lean
           declaration requires manual review in bench/gate/lean-drift.tsv.

  tables TOOLCHAIN_SET [LEAP_ELAB]
      Generate release/executable-abi/ and release/executable-loaders/ for this checkout's base
      Lean version over TOOLCHAIN_SET using LEAP_ELAB (default: leap/target/release/leap-elab)
      into temporary regular files, atomically replace the destinations on success (never
      following symlinks), and diff against the previous table on the same X.Y line.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import platform as platform_mod
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request

import kit_sources

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
TOOLCHAIN_FILE = Path("leap/lean-meta/lean-toolchain")
PATCHES_FILE = Path("leap/lean-meta/lean-patches.tsv")
SYSROOT_HEADERS = ("config.h", "lean.h", "mimalloc.h", "version.h")
DRIFT_TSV = Path("bench/gate/lean-drift.tsv")
RECIPE_PATHS = (
    "flake.nix",
    "flake.lock",
    "script/prepare-llvm-linux.sh",
    "script/prepare-llvm-macos.sh",
    "src/CMakeLists.txt",
    ".github/workflows/ci.yml",
    ".github/workflows/build-template.yml",
)
RECIPE_BASE_URL = "https://raw.githubusercontent.com/leanprover/lean4"
RC_VERSION_RE = re.compile(r"^(\d+)\.(\d+)\.(\d+)-rc([1-9]\d*)$")
TARGET_VERSION_RE = re.compile(r"^(\d+)\.(\d+)\.(\d+)(?:-rc([1-9]\d*))?$")


class Refused(Exception):
    """Stop the version bump and explain why."""


def host_platform() -> str:
    sys_arch = f"{platform_mod.system()}-{platform_mod.machine()}"
    mapping = {
        "Linux-x86_64": "linux-x86_64",
        "Linux-aarch64": "linux-aarch64",
        "Darwin-arm64": "darwin-aarch64",
    }
    if sys_arch not in mapping:
        raise Refused(f"unsupported host platform: {sys_arch}")
    return mapping[sys_arch]


def elan_home() -> Path:
    return Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")


def stock_toolchain_dir(version: str) -> Path:
    return elan_home() / "toolchains" / f"leanprover--lean4---v{version}"


def validate_rc_advance(old_version: str, new_version: str) -> tuple[int, int, int]:
    """Verify OLD_VERSION is an RC `X.Y.Z-rcN` advancing to a strictly newer `X.Y.Z-rcM` or stable `X.Y.Z`."""
    m_old = RC_VERSION_RE.fullmatch(old_version)
    if not m_old:
        raise Refused(
            f"bump_lean_version.py only advances a release candidate (X.Y.Z-rcN) to a later RC or stable release "
            f"of the same X.Y.Z; checkout is {old_version!r} (to add a stable patch row, edit lean-patches.tsv directly)"
        )
    m_new = TARGET_VERSION_RE.fullmatch(new_version)
    if not m_new:
        raise Refused(f"invalid target Lean version {new_version!r} (expected X.Y.Z or X.Y.Z-rcN)")
    old_xyz = (int(m_old[1]), int(m_old[2]), int(m_old[3]))
    new_xyz = (int(m_new[1]), int(m_new[2]), int(m_new[3]))
    if old_xyz != new_xyz:
        raise Refused(
            f"bump_lean_version.py only advances within the same X.Y.Z release; "
            f"checkout is {old_version}, requested {new_version}"
        )
    old_rc = int(m_old[4])
    if m_new[4] is not None:
        new_rc = int(m_new[4])
        if new_rc <= old_rc:
            raise Refused(f"target {new_version} is not strictly newer than {old_version}")
    return old_xyz


def read_base_version(repo: Path) -> str:
    raw = (repo / TOOLCHAIN_FILE).read_text().strip()
    if not raw.startswith("leanprover/lean4:v"):
        raise Refused(f"{TOOLCHAIN_FILE} does not start with leanprover/lean4:v: {raw!r}")
    return raw.removeprefix("leanprover/lean4:v")


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, stdout=subprocess.PIPE, text=True).stdout


def atomic_write_bytes(path: Path, data: bytes) -> None:
    """Atomically replace PATH with a regular file containing DATA, never following a symlink at PATH."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        os.chmod(tmp_path, 0o644)
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def ensure_targets_clean(repo: Path, rel_paths: list[str]) -> None:
    """Refuse if any target file has uncommitted working-tree or staged edits."""
    status = git(repo, "status", "--porcelain", "--", *rel_paths)
    dirty = [line[3:] for line in status.splitlines() if line.strip()]
    if dirty:
        raise Refused(f"target file(s) have uncommitted local edits: {', '.join(dirty)}")


def stock_metadata(stock: Path, expected_version: str) -> tuple[str, str, str]:
    """Return (githash, openssl_hex, leantar_version) from an installed stock Lean toolchain."""
    lean_bin = stock / "bin/lean"
    leantar_bin = stock / "bin/leantar"
    version_h = stock / "include/lean/version.h"
    if not lean_bin.is_file():
        raise Refused(
            f"stock Lean {expected_version} is not installed at {stock}: "
            f"run `elan toolchain install leanprover/lean4:v{expected_version}` first"
        )
    if not leantar_bin.is_file():
        raise Refused(f"stock toolchain lacks {leantar_bin}")
    if not version_h.is_file():
        raise Refused(f"stock toolchain lacks {version_h}")
    m = re.search(r'^#define\s+LEAN_VERSION_STRING\s+"([^"]+)"', version_h.read_text(), re.M)
    if not m or m[1] != expected_version:
        raise Refused(f"{version_h} reports LEAN_VERSION_STRING={m[1] if m else None!r}, expected {expected_version!r}")

    githash = subprocess.run([str(lean_bin), "--githash"], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    if not re.fullmatch(r"[0-9a-f]{40}", githash):
        raise Refused(f"{lean_bin} --githash returned unexpected value: {githash!r}")

    probe = 'import Lean\n#eval IO.println s!"0x{String.ofList (Nat.toDigits 16 Lean.openSSLVersion)}"\n'
    res = subprocess.run([str(lean_bin), "--stdin"], input=probe, check=True, stdout=subprocess.PIPE, text=True)
    ssl_lines = [line.strip() for line in res.stdout.splitlines() if line.strip().startswith("0x")]
    if len(ssl_lines) != 1 or not re.fullmatch(r"0x[0-9a-fA-F]+", ssl_lines[0]):
        raise Refused(f"could not read Lean.openSSLVersion from {lean_bin}: {res.stdout!r}")

    lt_out = subprocess.run([str(leantar_bin), "--version"], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    leantar_ver = lt_out.split()[-1] if lt_out.split() else ""
    if not re.fullmatch(r"\d+\.\d+\.\d+", leantar_ver):
        raise Refused(f"unexpected leantar --version output: {lt_out!r}")

    return githash, ssl_lines[0], leantar_ver


def plan_toolchains(repo: Path, old_version: str, new_version: str) -> tuple[dict[str, bytes], list[str]]:
    """Plan updates for all tracked non-kernel lean-toolchain files; return (writes, kernel_notices)."""
    tracked = [p for p in git(repo, "ls-files", "**/lean-toolchain", "lean-toolchain").splitlines() if p]
    old_text = f"leanprover/lean4:v{old_version}"
    new_bytes = f"leanprover/lean4:v{new_version}\n".encode()
    writes: dict[str, bytes] = {}
    kernel_notices: list[str] = []
    for rel in sorted(tracked):
        p = repo / rel
        cur = p.read_text().strip()
        if rel.startswith("kernel/"):
            if rel.startswith("kernel/tests/") and cur != f"leanprover/lean4:v{new_version}":
                kernel_notices.append(f"{rel} is {cur!r} (owned by kernel team; notify kernel coordinator)")
            continue
        if cur != old_text:
            raise Refused(f"{rel} contains {cur!r}, expected {old_text!r}")
        writes[rel] = new_bytes
    if str(TOOLCHAIN_FILE) not in writes:
        raise Refused(f"{TOOLCHAIN_FILE} was not among tracked lean-toolchain files")
    return writes, kernel_notices


def plan_patches_tsv(repo: Path, old_version: str, new_version: str, githash: str, openssl_hex: str) -> bytes:
    """Plan and validate leap/lean-meta/lean-patches.tsv for advancing a single RC row to NEW_VERSION."""
    path = repo / PATCHES_FILE
    lines = path.read_text().splitlines(keepends=True)
    data_rows: list[str] = []
    out: list[str] = []
    for line in lines:
        stripped = line.strip()
        if stripped and not stripped.startswith("#"):
            cols = stripped.split("\t")
            data_rows.append(cols[0])
            if cols[0] == old_version:
                out.append(f"{new_version}\t{githash}\t{openssl_hex}\n")
                continue
        out.append(line)
    if data_rows != [old_version]:
        raise Refused(
            f"{PATCHES_FILE} lists {data_rows!r}; expected a single base RC row [{old_version!r}]"
        )
    new_text = "".join(out)
    prev_bytecode = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location("lean_patches", repo / "bench/gate/lean-patches.py")
        assert spec is not None and spec.loader is not None
        lp = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(lp)
    finally:
        sys.dont_write_bytecode = prev_bytecode
    try:
        lp.parse_patches(new_text, new_version)
    except ValueError as e:
        raise Refused(f"updated {PATCHES_FILE} is invalid: {e}") from e
    return new_text.encode()


def plan_sysroot_headers(repo: Path, stock: Path) -> tuple[dict[str, bytes], dict[str, str]]:
    """Read stock's include/lean headers and return (writes_by_relpath, status_by_name)."""
    writes: dict[str, bytes] = {}
    status: dict[str, str] = {}
    for name in SYSROOT_HEADERS:
        src = stock / "include/lean" / name
        rel = f"leap/lean-sysroot/include/lean/{name}"
        dst = repo / rel
        if not src.is_file():
            raise Refused(f"stock toolchain lacks {src}")
        new_bytes = src.read_bytes()
        old_bytes = dst.read_bytes() if dst.is_file() else None
        if new_bytes == old_bytes:
            status[name] = "unchanged"
        else:
            writes[rel] = new_bytes
            status[name] = "changed"
    return writes, status


def verify_leantar_lock(repo: Path, leantar_ver: str) -> None:
    lock_dir = repo / "release/leantar" / leantar_ver
    if not (lock_dir / "Cargo.toml").is_file() or not (lock_dir / "Cargo.lock").is_file():
        raise Refused(
            f"release/leantar/{leantar_ver} lacks Cargo.toml/Cargo.lock: "
            f"fetch them from the leantar {leantar_ver} release named by stock Lean's CMakeLists.txt"
        )


def verify_stock_gnu_libraries(repo: Path, stock: Path, platform: str, version: str) -> None:
    """Verify stock's GNU files under lib/ match release/kit-sources/libraries.tsv for PLATFORM and VERSION."""
    old_tables = kit_sources.TABLES
    kit_sources.TABLES = repo / "release/kit-sources"
    try:
        known = kit_sources.libraries(platform, version)
    finally:
        kit_sources.TABLES = old_tables
    lib_dir = stock / "lib"
    if not lib_dir.is_dir():
        raise Refused(f"stock toolchain lacks {lib_dir}")
    found: dict[str, str] = {}
    for root, dirs, files in os.walk(lib_dir):
        root_p = Path(root)
        for name in sorted(dirs) + sorted(files):
            full = root_p / name
            rel = "lib/" + full.relative_to(lib_dir).as_posix()
            if not kit_sources.GNU.fullmatch(rel) and rel not in known:
                continue
            if full.is_symlink():
                found[rel] = f"-> {os.readlink(full)}"
            elif full.is_file():
                found[rel] = hashlib.sha256(full.read_bytes()).hexdigest()
    wrong = sorted(p for p in found.keys() | known.keys() if found.get(p) != known.get(p))
    if wrong:
        raise Refused(
            f"stock Lean {version} ({platform}) GNU libraries differ from release/kit-sources/libraries.tsv: "
            f"{', '.join(wrong)}"
        )


def fetch_recipe(url: str) -> bytes:
    with urllib.request.urlopen(url, timeout=60) as resp:
        return resp.read()


def plan_kit_sources(
    repo: Path,
    new_version: str,
    fetcher=None,
    base_url: str = RECIPE_BASE_URL,
) -> tuple[bytes, list[str]]:
    """Fetch NEW_VERSION's recipe files, build updated sources.tsv in memory, and validate all platforms."""
    all_needed = set(kit_sources.RECIPES) | set(kit_sources.DARWIN_RECIPES)
    if set(RECIPE_PATHS) != all_needed:
        raise Refused(f"RECIPE_PATHS out of sync with kit_sources: {set(RECIPE_PATHS) ^ all_needed}")

    sources_path = repo / "release/kit-sources/sources.tsv"
    prefix = f"lean-{new_version}/"
    fetch = fetcher or fetch_recipe
    new_rows: list[str] = []
    for rel in RECIPE_PATHS:
        url = f"{base_url}/v{new_version}/{rel}"
        try:
            data = fetch(url)
        except Exception as e:
            raise Refused(f"failed to fetch recipe {url}: {e}") from e
        digest = hashlib.sha256(data).hexdigest()
        new_rows.append(f"{digest}\t{prefix}{rel}\t{url}\n")

    existing = sources_path.read_text().splitlines(keepends=True)
    kept = [
        line for line in existing
        if line.startswith("#") or not line.strip() or not line.split("\t")[1].startswith(prefix)
    ]
    if kept and not kept[-1].endswith("\n"):
        kept[-1] += "\n"
    new_text = "".join(kept) + "".join(new_rows)

    # Validate in a temporary directory without touching the repo.
    with tempfile.TemporaryDirectory() as tmp:
        tmp_tables = Path(tmp)
        shutil.copy(repo / "release/kit-sources/libraries.tsv", tmp_tables / "libraries.tsv")
        (tmp_tables / "sources.tsv").write_text(new_text)
        old_tables = kit_sources.TABLES
        kit_sources.TABLES = tmp_tables
        try:
            for plat in kit_sources.COMPONENTS:
                kit_sources.rows(plat, [new_version])
        finally:
            kit_sources.TABLES = old_tables
    return new_text.encode(), [f"{prefix}{rel}" for rel in RECIPE_PATHS]


def plan_lean_drift(repo: Path, old_version: str, new_version: str) -> tuple[bytes | None, int, list[str]]:
    """Plan bench/gate/lean-drift.tsv updates for vOLD->vNEW and any prior (from_v -> vOLD) pairs.

    Carries forward reviewed rows only when (kind, name, digest_from, digest_to, code_digest) match
    identically. Refuses if OLD_VERSION's stock sources are missing. Returns (new_bytes_or_none,
    carried_count, needs_review_rows).
    """
    old_tag = f"v{old_version}"
    new_tag = f"v{new_version}"
    old_stock = stock_toolchain_dir(old_version)
    if not (old_stock / "src/lean").is_dir():
        raise Refused(
            f"cannot check Lean drift: {old_stock}/src/lean is not installed "
            f"(run `elan toolchain install leanprover/lean4:{old_tag}` first)"
        )

    drift_path = repo / DRIFT_TSV
    existing_lines = drift_path.read_text().splitlines(keepends=True) if drift_path.is_file() else []
    by_exact: dict[tuple[str, str, str, str], tuple[str, str, str, str]] = {}
    unresolved_by_old: dict[tuple[str, str], tuple[str, str, str, str]] = {}
    prior_from_versions: set[str] = set()
    for line in existing_lines:
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        cols = s.split("\t")
        if len(cols) < 8:
            continue
        fv, tv, kind, name, da, db, chash, note = cols[:8]
        by_exact[(fv, tv, kind, name)] = (da, db, chash, note)
        if tv == old_tag:
            prior_from_versions.add(fv)
            if kind == "unresolved":
                unresolved_by_old[(kind, name)] = (da, db, chash, note)

    drift_script = repo / "bench/gate/lean-drift.py"
    pairs_to_check: list[tuple[str, str]] = [(old_tag, new_tag)]
    for fv in sorted(prior_from_versions):
        fv_ver = fv.removeprefix("v")
        if fv != old_tag and (stock_toolchain_dir(fv_ver) / "src/lean").is_dir():
            pairs_to_check.append((fv, new_tag))

    added_rows: list[str] = []
    needs_review: list[str] = []
    for fv, tv in pairs_to_check:
        res = subprocess.run(
            [sys.executable, "-B", str(drift_script), "list", fv, tv, "--tsv"],
            cwd=repo,
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        for raw in res.stdout.splitlines():
            s = raw.strip()
            if not s or s.startswith("#"):
                continue
            cols = s.split("\t")
            _, _, kind, name, da, db, chash, _ = cols[:8]
            existing = by_exact.get((fv, tv, kind, name))
            if existing is not None and existing[:3] == (da, db, chash) and existing[3] and existing[3] != "TODO":
                continue
            carried_note: str | None = None
            if fv == old_tag and kind == "unresolved":
                prev = unresolved_by_old.get((kind, name))
                if prev is not None and prev[:3] == (da, db, chash) and prev[3] and prev[3] != "TODO":
                    carried_note = prev[3]
            elif fv != old_tag:
                prev = by_exact.get((fv, old_tag, kind, name))
                if prev is not None and prev[:3] == (da, db, chash) and prev[3] and prev[3] != "TODO":
                    carried_note = prev[3]
            if carried_note is not None:
                added_rows.append(f"{fv}\t{tv}\t{kind}\t{name}\t{da}\t{db}\t{chash}\t{carried_note}\n")
            else:
                needs_review.append(f"{fv}\t{tv}\t{kind}\t{name}\t{da}\t{db}\t{chash}\tTODO")

    if not added_rows:
        return None, 0, needs_review
    if not existing_lines:
        existing_lines = ["# Reviewed Lean-version drift items (from\tto\tkind\titem\tdigest_from\tdigest_to\tcode_digest\tnote)\n"]
    elif not existing_lines[-1].endswith("\n"):
        existing_lines[-1] += "\n"
    new_bytes = ("".join(existing_lines) + "".join(added_rows)).encode()
    return new_bytes, len(added_rows), needs_review


def cmd_bump(args: argparse.Namespace) -> int:
    repo = Path(args.repo).resolve()
    old_version = read_base_version(repo)
    new_version = args.new_version.removeprefix("v")
    validate_rc_advance(old_version, new_version)

    stock = stock_toolchain_dir(new_version)
    githash, openssl_hex, leantar_ver = stock_metadata(stock, new_version)
    platform = host_platform()

    verify_leantar_lock(repo, leantar_ver)
    verify_stock_gnu_libraries(repo, stock, platform, new_version)

    # Phase 1: prepare and validate all edits in memory before touching any file.
    tc_writes, kernel_notices = plan_toolchains(repo, old_version, new_version)
    patches_bytes = plan_patches_tsv(repo, old_version, new_version, githash, openssl_hex)
    header_writes, header_status = plan_sysroot_headers(repo, stock)
    sources_bytes, added_recipes = plan_kit_sources(repo, new_version)
    drift_bytes, carried, needs_review = plan_lean_drift(repo, old_version, new_version)

    all_writes: dict[str, bytes] = {
        **tc_writes,
        str(PATCHES_FILE): patches_bytes,
        **header_writes,
        "release/kit-sources/sources.tsv": sources_bytes,
    }
    if drift_bytes is not None:
        all_writes[str(DRIFT_TSV)] = drift_bytes

    ensure_targets_clean(repo, sorted(all_writes))

    # Phase 2: apply all validated writes atomically.
    for rel, data in sorted(all_writes.items()):
        atomic_write_bytes(repo / rel, data)

    print(f"Bumped Lean {old_version} -> {new_version} (githash={githash[:12]}, openssl={openssl_hex}, leantar={leantar_ver})")
    print(f"  lean-toolchain files updated ({len(tc_writes)}): {', '.join(sorted(tc_writes))}")
    print(f"  sysroot headers: {', '.join(f'{k}={v}' for k, v in header_status.items())}")
    if header_status.get("lean.h") == "changed" or header_status.get("mimalloc.h") == "changed":
        print("  WARNING: lean.h or mimalloc.h changed — inspect `git diff leap/lean-sysroot/include/lean/`!")
    print(f"  kit-sources recipes updated ({len(added_recipes)}) and verified for all 3 platforms; {platform} GNU libraries verified")
    print(f"  lean-drift.tsv: carried forward {carried} unchanged rows")
    for notice in kernel_notices:
        print(f"  KERNEL NOTICE: {notice}")
    if needs_review:
        print(f"  DRIFT ITEMS NEEDING REVIEW ({len(needs_review)}):", file=sys.stderr)
        for row in needs_review:
            print(f"    {row}", file=sys.stderr)
        return 2
    print("  Next: build new toolchain set, then run `release/bump_lean_version.py tables <SET>`.")
    return 0


def cmd_tables(args: argparse.Namespace) -> int:
    repo = Path(args.repo).resolve()
    version = read_base_version(repo)
    m = TARGET_VERSION_RE.fullmatch(version)
    if not m:
        raise Refused(f"invalid base Lean version {version!r}")
    maj, minor = int(m[1]), int(m[2])
    name = f"leanprover--lean4---v{version}"
    stock = stock_toolchain_dir(version)
    if not (stock / "bin/lean").is_file():
        raise Refused(f"stock Lean {version} is not installed at {stock}")
    toolchain_set = Path(args.toolchain_set).resolve()
    if not (toolchain_set / "modules.txt").is_file():
        raise Refused(f"{toolchain_set} is not a toolchain set (missing modules.txt)")
    leap_elab = Path(args.leap_elab).resolve() if args.leap_elab else repo / "leap/target/release/leap-elab"
    if not leap_elab.is_file():
        raise Refused(f"leap-elab binary not found at {leap_elab}")

    abi_path = repo / "release/executable-abi" / f"{name}.tsv"
    loaders_path = repo / "release/executable-loaders" / f"{name}.tsv"
    env = {**os.environ, "LEAP_TOOLCHAIN": str(toolchain_set)}

    # Generate both tables into temporary regular files first so a failure or symlink destination
    # never clobbers an older version's table.
    with tempfile.TemporaryDirectory() as tmp:
        tmp_loaders = Path(tmp) / "loaders.tsv"
        res = subprocess.run(
            [str(leap_elab), "executable-abi", version, str(stock), str(tmp_loaders)],
            env=env,
            check=True,
            stdout=subprocess.PIPE,
            text=True,
        )
        abi_bytes = res.stdout.encode()
        loaders_bytes = tmp_loaders.read_bytes()

    atomic_write_bytes(abi_path, abi_bytes)
    atomic_write_bytes(loaders_path, loaders_bytes)
    print(f"Wrote {abi_path.relative_to(repo)} and {loaders_path.relative_to(repo)}")

    prefix = f"leanprover--lean4---v{maj}.{minor}."
    for kind, target in (("abi", abi_path), ("loaders", loaders_path)):
        peers = sorted(
            p for p in target.parent.glob(f"{prefix}*.tsv")
            if p.name != target.name and not p.is_symlink()
        )
        if peers:
            prev = peers[-1]
            diff = subprocess.run(["diff", "-u", str(prev), str(target)], stdout=subprocess.PIPE, text=True)
            if diff.returncode == 0:
                print(f"  executable-{kind}: identical to {prev.name}")
            else:
                changed = sum(1 for l in diff.stdout.splitlines() if l.startswith(("+", "-")) and not l.startswith(("+++", "---")))
                print(f"  executable-{kind}: differs from {prev.name} ({changed} changed lines; review required per release/README.md)")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Advance a leap checkout from a Lean RC to a later RC or final release.")
    ap.add_argument("--repo", default=str(REPO), help=argparse.SUPPRESS)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_bump = sub.add_parser("bump", help="Advance X.Y.Z-rcN to a later RC or stable X.Y.Z")
    p_bump.add_argument("new_version", help="Target Lean version on the same X.Y.Z (e.g. 4.38.0 or 4.38.0-rc3)")
    p_bump.set_defaults(func=cmd_bump)

    p_tables = sub.add_parser("tables", help="Generate release/executable-{abi,loaders} for this checkout's Lean version")
    p_tables.add_argument("toolchain_set", help="Path to the built LEAP_TOOLCHAIN set for the new Lean version")
    p_tables.add_argument("leap_elab", nargs="?", default=None, help="Path to leap-elab binary (default: leap/target/release/leap-elab)")
    p_tables.set_defaults(func=cmd_tables)

    args = ap.parse_args(argv)
    try:
        return args.func(args)
    except Refused as e:
        print(f"bump_lean_version.py: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
