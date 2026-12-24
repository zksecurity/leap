#!/usr/bin/env python3
"""release/cache-portable.py CACHE NAME DIR DIR2: in the user's cache CACHE (~/.cache/leap), the entries of package NAME's
modules that a build in the workspace DIR and one in DIR2 both made and that leap keeps to their source paths, made
portable where the two builds agree, so that `leap cache pack` takes them. For the releases up to leap 0.14 alone: later
ones record such reads relative to the module themselves, and what they keep to its path has another reason.

leap 0.14 keeps a module's entry to its source path when the module read a file of its own package by an absolute path
(leap/src/build/user_cache.rs's `record_with_interface`), though a linter that looks for the package's files from the
module's path reads the same ones in every checkout. Two builds in workspaces whose paths have lengths of opposite
parity tell the two apart, as leap's own rule for a module that observed its path has it (`write_conditional`): when
they made the same artifact, the same messages and interface, and read the same files at the same places relative to
the module, with the same contents, each of them in the package under its canonical path, the module's elaboration does not depend on where the
package is. Its entry then names those files relative to the module (`parent_rel`), as leap records other modules'."""
import importlib.util
import json
import os
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
# cache-key.py's BLAKE3: the host's and the build machines' Python have none.
_spec = importlib.util.spec_from_file_location("cache_key", HERE / "cache-key.py")
assert _spec is not None and _spec.loader is not None
cache_key = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(cache_key)

Entry = dict[str, Any]
SITE = ("source_path", "real_source_path")


def path_key(key: str, source: str, real: str) -> str:
    """The index key of KEY's entry for the source path SOURCE, whose canonical path is REAL (`key_for_path`)."""
    parts = b"".join(len(p).to_bytes(8, "little") + p for p in (os.fsencode(source), os.fsencode(real)))
    out: bytes = cache_key.derive_key("leap module cache v3: path", bytes.fromhex(key) + parts)
    return out.hex()


def unscoped(entry: Entry, source: str, root: str) -> Entry | None:
    """ENTRY, the one of the module's file SOURCE, without its source path, the path of each absolute read relative to the
    module: none when its source or an absolute read is outside ROOT, the package's directory, or named by a path other
    than its canonical one. Through a symbolic link or a `..`, the file read is not the one at the path between the two
    names; a canonical path has neither, also of a file that does not exist."""
    if [entry.get(k) for k in SITE] != [source, source] or not source.startswith(root + "/"):
        return None
    reads = []
    for read in entry["reads"]:
        if read["kind"] == "external_abs":
            return None
        if read["kind"] == "abs":
            if not read["path"].startswith(root + "/") or os.path.realpath(read["path"]) != read["path"]:
                return None
            read = {**read, "path": os.path.relpath(read["path"], os.path.dirname(source))}
        reads.append(read)
    rest = {k: v for k, v in entry.items() if k not in SITE}
    return {**rest, "reads": sorted(reads, key=lambda r: json.dumps(r, sort_keys=True))}


def difference(first: Entry | None, second: Entry | None) -> str:
    """Why two builds' entries of a module, without their source paths, do not make a portable one; empty when they do."""
    if first is None or second is None:
        return "it was not built in both workspaces, or names a file outside the package, through a link or by `..`"
    fields = sorted(k for k in first.keys() | second.keys() if first.get(k) != second.get(k))
    if fields:
        return f"its two builds differ in {', '.join(fields)}"
    return "" if any(r["kind"] == "abs" for r in first["reads"]) else "no file it read by an absolute path is the reason"


def portable(cache: Path, name: str, first: str, second: str) -> tuple[list[str], dict[str, str]]:
    """Make the package's agreeing entries portable. The files of their modules, relative to the package, and those of the
    modules that stay at their path, each with the reason."""
    if len(first) % 2 == len(second) % 2:
        raise SystemExit(f"release/cache-portable.py: {first} and {second} have lengths of one parity")
    index = cache / "index"
    entries: dict[str, Entry] = {f.name: json.loads(f.read_text()) for f in index.iterdir() if f.is_file() and len(f.name) == 64}
    roots = [f"{d}/.lake/packages/{name}" for d in (first, second)]
    files = sorted({e["source_path"][len(root) + 1:] for e in entries.values() for root in roots
                    if e.get("source_path", "").startswith(root + "/")})
    made, kept = set(), {}
    for key, marker in entries.items():
        if marker.get("path_dependent") is not True or "source_path" in marker or marker.get("on_demand_imports") is True:
            continue
        for file in files:
            sources = [f"{root}/{file}" for root in roots]
            scoped = [entries.get(path_key(key, source, os.path.realpath(source))) for source in sources]
            if scoped == [None, None]:
                continue
            relative = [unscoped(e, source, root) if e is not None else None for e, source, root in zip(scoped, sources, roots)]
            # A marker with more is one leap compares the builds of itself.
            why = difference(*relative) if marker == {"path_dependent": True} else "leap's own comparison of its builds has not passed"
            if why or relative[0] is None:
                kept[file] = why
                continue
            reads = [{**r, "kind": "parent_rel"} if r["kind"] == "abs" else r for r in relative[0]["reads"]]
            staged = index / f"{key}.{os.getpid()}.tmp"
            staged.write_text(json.dumps({**relative[0], "reads": reads}, separators=(",", ":")))
            staged.rename(index / key)
            made.add(file)
    return sorted(made - kept.keys()), kept


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit("usage: release/cache-portable.py CACHE NAME DIR DIR2")
    package = sys.argv[2]
    made, kept = portable(Path(sys.argv[1]), package, os.path.realpath(sys.argv[3]), os.path.realpath(sys.argv[4]))
    for file in made:
        print(f"release/cache-portable.py: {package}: {file} is the same in both workspaces: made portable")
    for file, why in sorted(kept.items()):
        print(f"release/cache-portable.py: {package}: {file} stays at its path: {why}")
