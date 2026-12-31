#!/usr/bin/env python3
"""The source code of the GNU libraries in the kits of native executables, which their licenses want offered beside them: publish.py puts
an archive of it into each release that has kits, one for each platform.

kit-sources/libraries.tsv has the GNU files of a kit by SHA-256, and kit-sources/sources.tsv their source: public originals, by address and
SHA-256, of which COMPONENTS says what each platform's libraries are made from. A kit with any other GNU file is refused (`wrong`), and so is
a Lean version without its recipes (`rows`): find the source of what stock Lean has then, and add it to all three."""
from __future__ import annotations

import hashlib
import io
from pathlib import Path
import posixpath
import re
import subprocess
import tarfile
from typing import NamedTuple
import urllib.request

TABLES = Path(__file__).resolve().parent / "kit-sources"
GNU = re.compile(r"lib/(glibc/.*|[^/]*crt[^/]*|lib(gmp|gcc|atomic)[^/]*)")
COMPONENTS = {
    "linux-x86_64": ("glibc-2.26.tar.xz", "gcc-7.3.0.tar.xz", "gmp-6.3.0.tar.bz2", "nixpkgs-18.03/nixexprs.tar.xz"),
    "linux-aarch64": ("glibc-2.27.tar.xz", "gcc-7.4.0.tar.xz", "gmp-6.3.0.tar.bz2", "nixpkgs-19.03/nixexprs.tar.xz", "nixpkgs-19.03/locale-C.diff",
                      "nixpkgs-19.03/config.guess", "nixpkgs-19.03/config.sub"),
    "darwin-aarch64": ("gmp-6.3.0.tar.bz2", "homebrew/gmp-4.36.rb", "homebrew/gmp.rb"),
}
GMP_COMPONENTS = frozenset({"gmp-6.3.0.tar.bz2", "homebrew/gmp-4.36.rb", "homebrew/gmp.rb"})
DARWIN_GMP_FORMULAS = {(4, 36): "homebrew/gmp-4.36.rb", (4, 37): "homebrew/gmp.rb"}
RECIPES = ("flake.nix", "flake.lock", "script/prepare-llvm-linux.sh", "src/CMakeLists.txt", ".github/workflows/ci.yml", ".github/workflows/build-template.yml")
DARWIN_RECIPES = ("flake.nix", "flake.lock", "script/prepare-llvm-macos.sh", "src/CMakeLists.txt", ".github/workflows/ci.yml", ".github/workflows/build-template.yml")


def recipes_for(platform: str) -> tuple[str, ...]:
    return DARWIN_RECIPES if platform.startswith("darwin-") else RECIPES


class Refused(Exception):
    pass


class Source(NamedTuple):
    sha256: str
    place: str
    address: str


def table(name: str) -> list[list[str]]:
    return [line.split("\t") for line in (TABLES / name).read_text().splitlines() if not line.startswith("#")]


def minor_version(version: str) -> tuple[int, int]:
    """The (major, minor) Lean version of VERSION (so '4.38.0-rc2' counts as (4, 38))."""
    m = re.fullmatch(r"(\d+)\.(\d+)(?:\.\d+(?:-rc\d+)?)?", version)
    if not m:
        raise Refused(f"not a Lean version: {version!r}")
    return int(m[1]), int(m[2])


def version_matches(version: tuple[int, int], spec: str) -> bool:
    """Whether minor VERSION matches SPEC: '-', 'X.Y' (exact), '..X.Y' (at most X.Y), or 'A.B..X.Y' (inclusive)."""
    if spec == "-":
        return True
    if ".." in spec:
        lo, hi = spec.split("..", 1)
        if not hi or ".." in hi:
            raise Refused(f"not a Lean version range: {spec!r}")
        hi_v = minor_version(hi)
        if lo:
            lo_v = minor_version(lo)
            if lo_v > hi_v:
                raise Refused(f"inverted Lean version range: {spec!r}")
            return lo_v <= version <= hi_v
        return version <= hi_v
    return version == minor_version(spec)


def libraries(platform: str, patch: str) -> dict[str, str]:
    """The expected GNU files and links of PLATFORM's kit for Lean version PATCH, by place."""
    version = minor_version(patch)
    result: dict[str, str] = {}
    for what, of, place, versions in table("libraries.tsv"):
        if of == platform and version_matches(version, versions):
            if place in result:
                raise Refused(f"release/kit-sources/libraries.tsv has {place} twice for {platform} Lean {patch}")
            result[place] = what
    return result


def components_for(platform: str, patches: list[str]) -> list[str]:
    """The upstream source components needed for PLATFORM's kits across PATCHES."""
    gmp_minors = {minor_version(patch) for patch in patches if "lib/libgmp.a" in libraries(platform, patch)}
    darwin_formulas: set[str] = set()
    if platform.startswith("darwin-"):
        for minor in sorted(gmp_minors):
            if minor not in DARWIN_GMP_FORMULAS:
                raise Refused(f"no Homebrew GMP formula recorded for {platform} Lean {minor[0]}.{minor[1]}")
            darwin_formulas.add(DARWIN_GMP_FORMULAS[minor])
    return [
        c for c in COMPONENTS[platform]
        if (gmp_minors or c not in GMP_COMPONENTS)
        and (not platform.startswith("darwin-") or c not in DARWIN_GMP_FORMULAS.values() or c in darwin_formulas)
    ]


def rows(platform: str, patches: list[str]) -> list[Source]:
    """The originals of the archive for the kits of PLATFORM and of the Lean versions PATCHES."""
    listed = [Source(*row) for row in table("sources.tsv")]
    known = {s.place: s for s in listed}
    if len(known) != len(listed):
        raise Refused("release/kit-sources/sources.tsv has a place twice")
    components = components_for(platform, patches)
    places = [*components, *(f"lean-{patch}/{f}" for patch in patches for f in recipes_for(platform))]
    if lacks := [place for place in places if place not in known]:
        raise Refused(f"release/kit-sources/sources.tsv lacks {', '.join(lacks)}")
    return [known[place] for place in places]


def wrong(kit: Path, platform: str, patch: str) -> list[str]:
    """The GNU files and links of the archive KIT for Lean version PATCH that are not those whose source we have, those it has twice, and those
    it lacks, by the places that extracting gives them."""
    known = libraries(platform, patch)
    above = {posixpath.dirname(place) for place in known}
    found: dict[str, str] = {}
    with subprocess.Popen(["zstd", "-dcq", str(kit)], stdout=subprocess.PIPE) as unpacked:
        assert unpacked.stdout is not None
        with tarfile.open(fileobj=unpacked.stdout, mode="r|") as archive:
            for member in archive:
                path = posixpath.normpath(member.name)
                place = path.removeprefix("kit/")
                if place != path and (GNU.fullmatch(place) or place in known or place in above and not member.isdir()):
                    packed = archive.extractfile(member) if member.isfile() else None
                    what = hashlib.sha256(packed.read()).hexdigest() if packed is not None else f"-> {member.linkname}" if member.issym() else ""
                    found[place] = what if place not in found else ""
        unpacked.stdout.read()
    return sorted(f for f in found.keys() | known.keys() if found.get(f) != known.get(f))


def original(source: Source, store: Path) -> bytes:
    """SOURCE's file, from the directory STORE, which keeps it under its SHA-256, or else from its address."""
    kept = store / source.sha256
    data = kept.read_bytes() if kept.exists() else b""
    if hashlib.sha256(data).hexdigest() != source.sha256:
        with urllib.request.urlopen(source.address, timeout=60) as remote:
            data = remote.read()
        if (digest := hashlib.sha256(data).hexdigest()) != source.sha256:
            raise Refused(f"{source.address} has other bytes ({digest}) than release/kit-sources/sources.tsv says")
        store.mkdir(parents=True, exist_ok=True)
        part = store / f"{source.sha256}.part"
        part.write_bytes(data)
        part.rename(kept)
    return data


def pack(sources: list[Source], store: Path, to: Path, epoch: int) -> None:
    """The archive TO of SOURCES, with the README.md and the tables, all under its own name and of the time EPOCH: the same bytes each time."""
    by_place = {s.place: s for s in sources}
    ours = {name: TABLES / name for name in ("README.md", "sources.tsv", "libraries.tsv")}
    with tarfile.open(to, "w", format=tarfile.USTAR_FORMAT) as archive:
        for place in sorted([*by_place, *ours]):
            data = original(by_place[place], store) if place in by_place else ours[place].read_bytes()
            member = tarfile.TarInfo(f"{to.name.removesuffix('.tar')}/{place}")
            member.size, member.mtime = len(data), epoch
            archive.addfile(member, io.BytesIO(data))
