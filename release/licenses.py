#!/usr/bin/env python3
"""release/licenses.py CHECKOUT STOCK ROOT ARCH: the license texts of all that the release ROOT ships, written into it, and their
inventory, printed: a JSON object of each one's path from ROOT and its SHA-256, for the build's record (build.json). CHECKOUT is
leap's, STOCK the stock Lean toolchain the release takes files from, ARCH the machine it is built for (uname -m).

LICENSE and NOTICE are leap's. LICENSES is stock Lean's: it has the texts of Lean, LLVM (libc++ too), CaDiCaL and leantar. third-party/ has
the others: crates/NAME-VERSION/ of each crate linked into leap's binaries, leap-claim-verifier among them, and into stock's leantar (by the
lock file of its release, leantar/VERSION/), rust/ of Rust's standard library, tools and the LLVM they use, libuv/, musl/ (leantar's C
library), leap-kernel/ with the kernel's own notice, and README.md, which says what is from where.

A crate without a license text ends it, and so does one whose license is not in ACCEPTED: someone has to read that license
first. So does a binary that names a crate which is not among those collected (`embedded`), and a leantar of another version.
The text of a crate whose package leaves it out is in crate-licenses/, and verifier-licenses.py lists what the verifier has.
`wrong` holds an archive against the inventory, and `kit_wrong` the kit of native executables, whose texts are kit-licenses/."""
from __future__ import annotations

from collections.abc import Iterable, Iterator
import hashlib
import json
import posixpath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Any

# Licenses (Cargo.toml's `license`) under which a crate may be linked into a release: each lets leap's binaries have it with its text. The
# MPL's also wants its source to be found, which README.md says, and any change to the crate's files to be published.
ACCEPTED = {
    "MIT", "MIT OR Apache-2.0", "MIT/Apache-2.0", "Apache-2.0", "Apache-2.0 OR MIT", "Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT",
    "BSD-3-Clause", "BSD-3-Clause AND BSD-2-Clause", "CC0-1.0 OR Apache-2.0 OR Apache-2.0 WITH LLVM-exception",
    "CC0-1.0 OR MIT-0 OR Apache-2.0", "(MIT OR Apache-2.0) AND Unicode-3.0", "MPL-2.0+", "Unlicense OR MIT", "Zlib", "Zlib OR Apache-2.0 OR MIT",
    "Apache-2.0 OR BSL-1.0", "BSD-2-Clause OR Apache-2.0 OR MIT", "0BSD OR MIT OR Apache-2.0", "MIT OR Zlib OR Apache-2.0", "Apache-2.0 OR BSD-3-Clause",
    "ISC", "BSL-1.0", "MPL-2.0",
}
TEXT = re.compile(r"(licen[cs]e|copying|copyright|notice|unlicense)", re.I)
# zstd is under the BSD license or the GPL: leap has it under the first, whose text is beside this one.
OTHER = {Path("zstd/COPYING")}
CRATES_IO = "registry+https://github.com/rust-lang/crates.io-index"
# The repositories that crates may come from.
REPOSITORIES = {"https://github.com/openvm-org/openvm", "https://github.com/openvm-org/stark-backend", "https://github.com/zcash/halo2",
                "https://github.com/zksecurity/vlean"}
GIT = re.compile(r"git\+(https://[^?#]+?)(?:\.git)?(?:\?[^#]*)?#([0-9a-f]{40})")
# The texts that packages leave out, in directories named REPOSITORY-COMMIT, as a package says which commit it was made of.
LEFT_OUT = Path(__file__).resolve().parent / "crate-licenses"
LEFT_OUT_NAMES = {"LICENSE", "LICENSE-APACHE", "LICENSE-MIT", "LICENSE-ZLIB.md", "APACHE_license", "MIT_license", "COPYING"}
# What rustc leaves in a binary of the crates linked into it: the paths of the sources that its panics name.
EMBEDDED = re.compile(rb"registry/src/[^/\0]+/([A-Za-z0-9_-]+-[0-9]+\.[0-9]+\.[0-9]+[A-Za-z0-9.+-]*)/")
README = """# Third-party software in this release

leap itself is under `../LICENSE`, with `../NOTICE`, and its kernel's notice is `leap-kernel/NOTICE`. This directory and `../LICENSES` have the licenses of what else the release contains.

| What | Where it is used | License text |
|---|---|---|
| Lean's sources, `leantar` itself, CaDiCaL, LLVM's libc++ | `src/lean`, `bin/leantar`, `toolchain/bin/cadical`, `bin/leap-elab` | `../LICENSES` |
| libuv | `bin/leap-elab` | `libuv/` |
| musl | `bin/leantar` | `musl/` |
| Rust's standard library, and `opt`, `llc`, `rust-lld` and `libLLVM` as Rust ships them | the binaries in `bin/`, `sysroot/` | `rust/`, and LLVM's in `../LICENSES` |

These Rust crates are what Cargo's normal dependencies let be linked into leap's binaries or into `leantar`: procedural macros and crates that nothing uses are among them. They are unmodified but for `openvm-cpu-backend`, whose README says what is changed. Each one's text is in `crates/NAME-VERSION/`, and its source at the address given.

| Crate | Version | License | Dependency of | Source |
|---|---|---|---|---|
"""


class Refused(Exception):
    pass


def linked(metadata: dict[str, Any]) -> list[dict[str, Any]]:
    """The packages from elsewhere that the root package of METADATA (`cargo metadata`) is linked with: those its normal dependencies
    reach, and not what only builds or tests need."""
    nodes = {n["id"]: n for n in metadata["resolve"]["nodes"]}
    seen: set[str] = set()
    todo = [metadata["resolve"]["root"]]
    while todo:
        if (package := todo.pop()) not in seen:
            seen.add(package)
            todo += [d["pkg"] for d in nodes[package]["deps"] if any(k["kind"] is None for k in d["dep_kinds"])]
    return sorted((p for p in metadata["packages"] if p["id"] in seen and p["source"] is not None), key=lambda p: (p["name"], p["version"]))


def texts(crate: Path) -> list[Path]:
    """The license files of the CRATE's sources, of code it brings along too, by their paths in it."""
    return sorted(f for p in crate.rglob("*") if p.is_file() and TEXT.match(p.name) and p.suffix not in (".rs", ".c", ".h")
                  and (f := p.relative_to(crate)) not in OTHER)


def origin(package: dict[str, Any]) -> str | None:
    """Where the source of PACKAGE is: none when crates may not come from there."""
    if package["source"] == CRATES_IO:
        return f"https://crates.io/crates/{package['name']}/{package['version']}"
    at = GIT.fullmatch(package["source"])
    return f"{at[1]}/tree/{at[2]}" if at and at[1] in REPOSITORIES else None


def its_texts(package: dict[str, Any], left_out: Path = LEFT_OUT) -> tuple[Path, list[Path]]:
    """The license files of PACKAGE, by their paths in a directory: in the package itself, else at the root of the repository that it is in,
    or in LEFT_OUT from the commit that the package was made of."""
    crate = Path(package["manifest_path"]).parent
    if found := texts(crate):
        return crate, found
    if package["source"] != CRATES_IO:
        root = next((d for d in crate.parents if (d / ".git").exists()), crate)
        return root, sorted(Path(f.name) for f in root.iterdir() if f.is_file() and TEXT.match(f.name))
    made_of = crate / ".cargo_vcs_info.json"
    commit = json.loads(made_of.read_text())["git"]["sha1"] if made_of.exists() else ""
    root = next((d for d in left_out.glob("*-*") if d.name.rsplit("-", 1)[1] == commit), crate)
    return root, sorted(Path(f.name) for f in root.iterdir() if root != crate and f.is_file() and f.name in LEFT_OUT_NAMES)


def open_case(package: dict[str, Any], left_out: Path = LEFT_OUT) -> str | None:
    """Why a release may not have PACKAGE yet."""
    what = f"{package['name']} {package['version']}"
    if origin(package) is None:
        return f"{what} is not from crates.io but {package['source']}"
    if package["license"] is None:
        file = package.get("license_file")
        return f"{what} names no license" + (f", but a text of its own, {file}: read it" if file else "")
    if package["license"] not in ACCEPTED:
        return f"the license of {what}, {package['license']}, is not among those accepted: read it, then add it to ACCEPTED"
    return None if its_texts(package, left_out)[1] else f"{what} has no license text"


def merged(users: Iterable[list[dict[str, Any]]]) -> list[dict[str, Any]]:
    """The packages of all USERS, each once, by name and version, which name the directory of its texts: refused when two sources have one."""
    packages: dict[tuple[str, str], dict[str, Any]] = {}
    for p in (p for linked_with in users for p in linked_with):
        if (other := packages.setdefault((p["name"], p["version"]), p))["source"] != p["source"]:
            raise Refused(f"{p['name']} {p['version']} is from two sources, {other['source']} and {p['source']}")
    return [p for _, p in sorted(packages.items())]


def crates(users: dict[str, list[dict[str, Any]]], to: Path, left_out: Path = LEFT_OUT) -> str:
    """The license texts of the packages that each of USERS is linked with, copied to TO/NAME-VERSION, and their rows of README.md."""
    packages = merged(users.values())
    if cases := [case for p in packages if (case := open_case(p, left_out))]:
        raise Refused("; ".join(cases))
    rows = []
    for p in packages:
        name, version = p["name"], p["version"]
        source, found = its_texts(p, left_out)
        for f in found:
            target = to / f"{name}-{version}" / f
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / f, target)
        by = ", ".join(user for user, ps in users.items() if any((q["name"], q["version"]) == (name, version) for q in ps))
        rows.append(f"| {name} | {version} | {p['license']} | {by} | {origin(p)} |\n")
    return "".join(rows)


def embedded(binary: bytes) -> set[str]:
    """The crates, as NAME-VERSION, that BINARY names: some of those linked into it, never others."""
    return {m.decode() for m in EMBEDDED.findall(binary)}


def pinned(paths: list[str]) -> dict[str, str]:
    """Where a release has the texts that a checkout has at PATHS (all of its files): its place, and the file."""
    fixed = {"LICENSE": "LICENSE", "NOTICE": "NOTICE", "third-party/leap-kernel/NOTICE": "kernel/NOTICE"}
    return fixed | {p.removeprefix("release/"): p for p in paths if p.startswith("release/third-party/")}


def target_triples(platform_or_arch: str) -> tuple[str, str]:
    """Return `(leap_target, leantar_target)` for a platform (`linux-x86_64`, `linux-aarch64`, `darwin-aarch64`)
    or legacy arch (`x86_64`, `aarch64`)."""
    match platform_or_arch:
        case "linux-x86_64" | "x86_64":
            return ("x86_64-unknown-linux-gnu", "x86_64-unknown-linux-musl")
        case "linux-aarch64" | "aarch64":
            return ("aarch64-unknown-linux-gnu", "aarch64-unknown-linux-musl")
        case "darwin-aarch64":
            return ("aarch64-apple-darwin", "aarch64-apple-darwin")
        case _:
            raise Refused(f"unsupported platform or arch: {platform_or_arch}")


def binaries(platform_or_arch: str) -> dict[str, str]:
    """The binaries of a release for the platform, each with whose lock file it is of. The claim verifier confines itself with what
    only Linux has."""
    verifier = {} if platform_or_arch.startswith("darwin-") else {"bin/leap-claim-verifier": "leap-claim-verifier"}
    return {"bin/leap-elab": "leap", "bin/leap-launch": "leap", "bin/leantar": "leantar"} | verifier


def rust(checkout: Path, *cmd: str) -> str:
    """What CMD prints with the Rust toolchain that CHECKOUT pins, which applies in leap/."""
    return subprocess.run(cmd, cwd=checkout / "leap", stdout=subprocess.PIPE, text=True, check=True).stdout


def graph(checkout: Path, manifest: Path, target: str) -> list[dict[str, Any]]:
    """The packages that the one at MANIFEST is linked with for TARGET, by its lock file."""
    return linked(json.loads(rust(checkout, "cargo", "metadata", "--locked", "--format-version", "1", "--filter-platform", target, "--manifest-path", str(manifest))))


def collect(checkout: Path, stock: Path, root: Path, arch: str) -> dict[str, str]:
    leap_target, leantar_target = target_triples(arch)
    third = root / "third-party"
    for place, f in pinned([str(p.relative_to(checkout)) for p in (checkout / "release/third-party").rglob("*") if p.is_file()]).items():
        (root / place).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(checkout / f, root / place)
    shutil.copyfile(stock / "LICENSES", root / "LICENSES")
    docs = Path(rust(checkout, "rustc", "--print", "sysroot").strip()) / "share/doc/rust"
    (third / "rust").mkdir()
    for f in ("COPYRIGHT.html", "COPYRIGHT-library.html"):
        shutil.copyfile(docs / f, third / "rust" / f)
    shutil.copytree(docs / "licenses", third / "rust/licenses")
    version = subprocess.run([root / "bin/leantar", "--version"], stdout=subprocess.PIPE, text=True, check=True).stdout.split()[-1]
    if not (lock := checkout / "release/leantar" / version).is_dir():
        raise Refused(f"release/leantar has no Cargo.toml and Cargo.lock of leantar {version}: take those of the release that stock Lean's CMakeLists.txt names")
    with tempfile.TemporaryDirectory() as d:
        shutil.copytree(lock, Path(d) / "leantar")
        (Path(d) / "leantar/src").mkdir()
        for f in ("lib.rs", "main.rs", "tar.rs"):  # cargo wants the targets' files
            (Path(d) / "leantar/src" / f).touch()
        users = {"leap": graph(checkout, checkout / "leap/Cargo.toml", leap_target),
                 "leantar": graph(checkout, Path(d) / "leantar/Cargo.toml", leantar_target)}
        if "leap-claim-verifier" in binaries(arch).values():
            users["leap-claim-verifier"] = graph(checkout, checkout / "leap/claim-verifier/Cargo.toml", leap_target)
    (third / "README.md").write_text(README + crates(users, third / "crates"))
    for binary, user in binaries(arch).items():
        if unknown := embedded((root / binary).read_bytes()) - {f"{p['name']}-{p['version']}" for p in users[user]}:
            raise Refused(f"{binary} has crates that {user}'s lock file does not: {', '.join(sorted(unknown))}")
    files = sorted(["LICENSE", "NOTICE", "LICENSES", *(str(p.relative_to(root)) for p in third.rglob("*") if p.is_file())])
    if empty := [f for f in files if not (root / f).stat().st_size]:
        raise Refused(f"empty: {', '.join(empty)}")
    return {f: hashlib.sha256((root / f).read_bytes()).hexdigest() for f in files}


def kept(archive: tarfile.TarFile, name: str, files: set[str]) -> Iterator[tuple[str, bytes]]:
    """What ARCHIVE has at the places FILES of its directory NAME and under third-party/, in its own order, as a compressed one cannot be read
    otherwise in reasonable time: each place, as extracting takes its path, with nothing for what is no file."""
    for member in archive:
        path = posixpath.normpath(member.name)
        place = path.removeprefix(f"{name}/")
        if place != path and (place in files or place.startswith("third-party/") and not member.isdir()):
            packed = archive.extractfile(member) if member.isfile() else None
            yield place, packed.read() if packed is not None else b""


def digests(texts: Iterable[tuple[str, bytes]]) -> dict[str, str]:
    """The SHA-256 of TEXTS by place, "" for one that is empty or there twice: extracting keeps the last."""
    found: dict[str, str] = {}
    for place, data in texts:
        found[place] = hashlib.sha256(data).hexdigest() if data and place not in found else ""
    return found


def wrong(archive: tarfile.TarFile, name: str, platform: str, inventory: dict[str, str], commit: dict[str, str]) -> list[str]:
    """What the license files of the release directory NAME of ARCHIVE, a release for PLATFORM, lack, or have twice or with other bytes, against the build's INVENTORY,
    which itself is to have the texts of its COMMIT (their SHA-256 by place: `pinned`), stock's, Rust's, and one of every crate that the archive's
    binaries name."""
    named: set[str] = set()
    programs = binaries(platform)

    def read() -> Iterator[tuple[str, bytes]]:
        for place, data in kept(archive, name, {*inventory, *commit, *programs, "LICENSE", "NOTICE", "LICENSES"}):
            named.update(embedded(data) if place in programs else ())
            yield place, data
    found = digests(read())
    lacks = {f for f in programs if not found.pop(f, "")}
    want = {"LICENSES", "third-party/README.md", "third-party/rust/COPYRIGHT.html", "third-party/rust/COPYRIGHT-library.html"}
    lacks |= {f for f in want if f not in inventory} | {f for f, d in commit.items() if inventory.get(f) != d}
    lacks |= {f for f in found.keys() | inventory.keys() if found.get(f) != inventory.get(f)}
    have = {f.split("/")[2] for f in inventory if f.startswith("third-party/crates/")}
    return sorted(lacks | {f"third-party/crates/{c}" for c in named - have})


def kit_pinned(paths: list[str]) -> dict[str, str]:
    """`pinned` for the kit of native executables (executable-kit.sh)."""
    roots = {"release/kit-licenses/": "third-party/", "release/third-party/libuv/": "third-party/libuv/"}
    return {place + p.removeprefix(root): p for p in paths for root, place in roots.items() if p.startswith(root)}


def kit_wrong(kit: Path, commit: dict[str, str]) -> list[str]:
    """What the archive KIT of native executables lacks of stock's two license files and the texts of its COMMIT (`kit_pinned`), or has otherwise."""
    with subprocess.Popen(["zstd", "-dcq", str(kit)], stdout=subprocess.PIPE) as unpacked:
        assert unpacked.stdout is not None
        try:
            with tarfile.open(fileobj=unpacked.stdout, mode="r|") as archive:
                found = digests(kept(archive, "kit", {"LICENSE", "LICENSES", *commit}))
        except tarfile.TarError:
            found = {}
        unpacked.stdout.read()
    if unpacked.returncode or not found:
        return [f"all, as {kit.name} is no whole archive"]
    stock = {f for f in ("LICENSE", "LICENSES") if not found.pop(f, "")}
    return sorted(stock | {f for f in found.keys() | commit.keys() if found.get(f) != commit.get(f)})


def main(argv: list[str]) -> int:
    if len(argv) != 4:
        print((__doc__ or "").split("\n\n")[0], file=sys.stderr)
        return 2
    try:
        print(json.dumps(collect(Path(argv[0]), Path(argv[1]), Path(argv[2]), argv[3]), indent=1))
    except Refused as e:
        print(f"release/licenses.py: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
