#!/usr/bin/env python3
"""bench/gate/lean-layouts.py: verify Lean constructor layouts and field offsets assumed by leap's Rust code
against the branch's target Lean toolchain (`leap/lean-meta/lean-toolchain`).

Catches cross-version merges and toolchain bumps where Rust code assumes a field index, scalar offset, object
count, or constructor tag that differs in the branch's Lean version (such as `Lean.ModuleData.isModule` at
scalar offset `(7, 0)` on Lean 4.37 vs `(5, 0)` on Lean 4.36, or `Lean.EnvironmentHeader` growing from 5 to 6
scalar bytes on Lean 4.39).

Usage:
  bench/gate/lean-layouts.py check [--worktree] [REV]
  bench/gate/lean-layouts.py seed

Performs two checks in one cached stock `lean --run` invocation against `Init`, `Std`, `Lean`, and `Lake`:
1. Generated views (`leap/lean-rt/src/views.rs`): every non-`Leap.*` type in `leap/lean-rt/src/views.list`
   must exist in the target toolchain, trivial single-field structures must remain type aliases, and every
   other type's `impl Shape` constructor tags, object counts, and minimum byte sizes must match Lean's
   `Lean.Compiler.LCNF.getCtorLayout` (using `_impl` constructors for computed fields).
2. Hand-written raw layout accesses (`bench/gate/lean-layouts.tsv`): every non-test Rust file under
   `leap/src`, `leap/lean-rt/src`, and `leap/lean-native/src` (outside generated files and generic runtime
   internals) that uses `scalar_field`/`set_scalar_field`/`scalar_at`/`set_scalar_at`, `usize_field`/
   `set_usize_field`, `obj_field`, `Obj::ctor`/`Obj::ctor_scalar`, `.num_objs() <op> <int>`, or hardcoded
   `.field`/`.set_field`/`.replace_field`/`.update_field`/`.try_update_field` indices must have a row in
   `bench/gate/lean-layouts.tsv`. The table stores:
     type	NAME	LAYOUT
     file	PATH	TYPES	LAYOUT_HASH	SITES_HASH
   Each referenced Lean type has one human-readable `type` row with its full constructor/field layout in the
   target toolchain so layout diffs and errors name the exact type and field change. Each `file` row lists
   the Lean types whose layouts `PATH` assumes (or `-` for host-internal objects), the 12-hex digest of those
   types' layouts when the file was audited (so a file cleanly merged from another Lean version still fails
   even when the branch's `type` row already matches its toolchain), and the 12-hex digest of the sorted
   multiset of normalized raw layout calls in `PATH` (ignoring local variable names, comments, and line
   numbers).

The `lean --run` query result is cached under `${XDG_CACHE_HOME:-~/.cache}/leap-gates/lean-layouts/` keyed by the
toolchain string, `lean --version`, the query source, and the sorted list of queried type names.

`seed` recomputes `type` rows and `LAYOUT_HASH`/`SITES_HASH` in `bench/gate/lean-layouts.tsv` from the
working tree while keeping each file's `TYPES` column (new files are seeded with `TYPES = ?`, which `check`
rejects until audited).

Limits:
- `Leap.*`, `LeapMeta.*`, and `LeapServer.*` types defined in `leap/lean-meta/` are checked by
  `views_are_current` and `bench/ci/job.sh`'s `checks` job via `lake exe leap-views`.
- Generic runtime internals (`obj.rs`, `view.rs`, `interp.rs`, `prog.rs`), generated files (`views.rs`,
  `calls.rs`, `overrides.rs`), and test-only files (`format_fixtures.rs`, `test_util.rs`, `*_tests.rs`,
  `tests.rs`, `*/tests/*`) are excluded.
- Dynamic `.field(i)` accesses using a non-constant local variable (such as `for i in 0..o.num_objs()`) are
  not treated as hardcoded field indices.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOTS = ("leap/src", "leap/lean-rt/src", "leap/lean-native/src")
TOOLCHAIN_FILE = "leap/lean-meta/lean-toolchain"
VIEWS_LIST = "leap/lean-rt/src/views.list"
VIEWS_RS = "leap/lean-rt/src/views.rs"
TABLE = "bench/gate/lean-layouts.tsv"

TABLE_HEADER = (
    "# Hand-written Rust accesses to Lean object layouts, checked by bench/gate/lean-layouts.py against leap/lean-meta/lean-toolchain.\n"
    "# Prefer generated typed views in leap/lean-rt/src/views.rs (views.list) over adding raw layout sites.\n"
    "# Format:\n"
    "#   type\tNAME\tLAYOUT\n"
    "#   file\tPATH\tTYPES\tLAYOUT_HASH\tSITES_HASH\n"
)

EXEMPT_FILES = frozenset({
    "leap/lean-rt/src/views.rs",
    "leap/lean-rt/src/calls.rs",
    "leap/lean-rt/src/overrides.rs",
    "leap/lean-rt/src/obj.rs",
    "leap/lean-rt/src/view.rs",
    "leap/lean-rt/src/interp.rs",
    "leap/lean-rt/src/prog.rs",
    "leap/src/build/format_fixtures.rs",
    "leap/src/elab/lean_meta/test_util.rs",
})

# Comments, raw/plain string literals, and char literals replaced with same-length placeholders.
LITERALS = re.compile(
    "|".join([
        r"//[^\n]*",
        r"/\*.*?\*/",
        r'(?<!\w)b?r(#*)"[\s\S]*?"\1',
        r'"(?:\\.|[^"\\])*"',
        r"'(?:\\.|[^'\\])'",
    ]),
    re.S,
)

# Balanced-brace scanner for `#[cfg(test)]` modules/items and `#[test]` functions.
TEST_ATTR = re.compile(
    r"#\s*\[\s*(?:cfg\s*\(\s*test\s*\)|test)\s*\]"
    r"(?:\s*#\[[^\]]*\])*"
    r"\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?(?:const\s+)?(?:mod|fn)\b[^{;]*\{"
    r"|[{}]"
)

IDX = r"(?:\d+|(?:[a-z_][a-z0-9_]*::)*[A-Z][A-Z0-9_]+)"

PAT_SCALAR = re.compile(
    r"\b(scalar_field|set_scalar_field|scalar_at|set_scalar_at)\s*(?:::<([^>]+)>)?\s*\("
)
PAT_USIZE = re.compile(r"\b(usize_field|set_usize_field)\s*\(")
PAT_OBJ_FIELD = re.compile(r"\b(obj_field)\s*\(")
PAT_CTOR = re.compile(r"\bObj::(ctor|ctor_scalar)\s*(?:::<([^>]+)>)?\s*\(")
PAT_NUM_OBJS = re.compile(r"\.num_objs\s*\(\s*\)\s*([!=<>]+)\s*(\d+)")
PAT_FIELD = re.compile(
    rf"\.\s*(field|set_field|replace_field|update_field|try_update_field)\s*\("
)
PAT_IDX_ONLY = re.compile(rf"^{IDX}$")

LEAN_QUERY_SRC = r'''import Lean
open Lean Compiler.LCNF

def formatField : CtorFieldInfo → String
  | .object i _ => s!"o{i}"
  | .usize i => s!"u{i}"
  | .scalar sz off _ => s!"s{sz}@{off}"
  | .erased => "e"
  | .void => "v"
  | .spilled _ _ _ => "sp"

unsafe def main (args : List String) : IO Unit := do
  let inputPath :: _ := args | throw (IO.userError "missing input path")
  let lines := (← IO.FS.readFile inputPath).splitOn "\n" |>.filter (!·.isEmpty)
  initSearchPath (← findSysroot)
  let env ← importModules #[
    { module := `Init, importAll := true },
    { module := `Std, importAll := true },
    { module := `Lean, importAll := true },
    { module := `Lake, importAll := true }
  ] {} (loadExts := false)
  let ctx : Core.Context := { fileName := "<lean-layouts>", fileMap := default }
  let action : Meta.MetaM Unit := do
    for raw in lines do
      let n := raw.toName
      let some (.inductInfo iv) := (← getEnv).find? n
        | IO.println s!"MISSING\t{raw}"
      if let some info ← hasTrivialImpureStructure? n then
        IO.println s!"TRIVIAL\t{raw}\t{info.ctorName}:{info.numParams}:{info.fieldIdx}"
      else
        let mut ctors : Array String := #[]
        for c in iv.ctors do
          let rt := if (← getEnv).contains (c ++ `_impl) then c ++ `_impl else c
          let layout ← getCtorLayout rt
          let ci := layout.ctorInfo
          let .ctorInfo cinfo ← getConstInfo rt | continue
          let fnames ← Meta.forallTelescopeReducing cinfo.type fun xs _ => do
            let mut out := #[]
            for j in [0:cinfo.numFields] do
              let decl ← xs[cinfo.numParams + j]!.fvarId!.getDecl
              let nm := if decl.userName.hasMacroScopes then s!"f{j}" else decl.userName.toString
              out := out.push nm
            return out
          let mut fparts : Array String := #[]
          for j in [0:layout.fieldInfo.size] do
            let fi := layout.fieldInfo[j]!
            let fn := fnames.getD j s!"f{j}"
            fparts := fparts.push s!"{fn}={formatField fi}"
          ctors := ctors.push s!"{c.toString}[{ci.cidx}:{ci.size}:{ci.usize}:{ci.ssize};{String.intercalate "," fparts.toList}]"
        IO.println s!"OK\t{raw}\t{String.intercalate "|" ctors.toList}"
  let _ ← (action.run' {}).toIO ctx { env }
'''


def short_hash(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:12]


def strip_code(text: str) -> str:
    """Replace comments and literal contents with spaces of equal length (preserving offsets)."""
    def blank(m: re.Match[str]) -> str:
        s = m.group(0)
        if s.startswith("/"):
            return re.sub(r"[^\n]", " ", s)
        return s[0] + " " * (len(s) - 2) + s[-1]
    return LITERALS.sub(blank, text)


def test_spans(c: str) -> list[tuple[int, int]]:
    """Byte ranges of `#[cfg(test)]` modules/functions and `#[test]` functions in stripped code `c`."""
    spans: list[tuple[int, int]] = []
    stack: list[tuple[int, bool]] = []
    for m in TEST_ATTR.finditer(c):
        t = m.group(0)
        if t.startswith("#"):
            stack.append((m.start(), True))
        elif t == "{":
            stack.append((m.start(), False))
        elif t == "}" and stack:
            start, is_test = stack.pop()
            if is_test:
                spans.append((start, m.end()))
    return spans


def extract_paren_args(c: str, open_paren: int) -> list[str]:
    """Split top-level comma-separated arguments inside balanced `(...)` starting at `open_paren`."""
    depth_p = depth_b = depth_c = 0
    args: list[str] = []
    cur: list[str] = []
    i = open_paren + 1
    n = len(c)
    while i < n:
        ch = c[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            if depth_p == 0 and depth_b == 0 and depth_c == 0:
                piece = " ".join("".join(cur).split())
                if piece:
                    args.append(piece)
                return args
            depth_p -= 1
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b -= 1
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c -= 1
        elif ch == "," and depth_p == 0 and depth_b == 0 and depth_c == 0:
            args.append(" ".join("".join(cur).split()))
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    piece = " ".join("".join(cur).split())
    if piece:
        args.append(piece)
    return args


def normalize_array_arg(expr: str) -> str:
    """Normalize an array literal `[e1, e2, ...]` in `Obj::ctor` to its element count `[N]`."""
    s = expr.strip()
    if not (s.startswith("[") and s.endswith("]")):
        return s
    inner = s[1:-1].strip()
    if not inner:
        return "[0]"
    depth_p = depth_b = depth_c = 0
    count = 1
    has_trailing = False
    for ch in inner:
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p -= 1
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b -= 1
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c -= 1
        elif ch == ";" and depth_p == 0 and depth_b == 0 and depth_c == 0:
            return s  # `[expr; N]` repeat literal: keep as-is
        elif ch == "," and depth_p == 0 and depth_b == 0 and depth_c == 0:
            count += 1
            has_trailing = True
        elif not ch.isspace():
            has_trailing = False
    if has_trailing:
        count -= 1
    return f"[{count}]"


def normalize_index_expr(expr: str) -> str:
    """Collapse whitespace around an index/offset expression."""
    return " ".join(expr.split())


QUICK_TOKENS = (
    "scalar_field",
    "scalar_at",
    "usize_field",
    "obj_field",
    "Obj::ctor",
    "num_objs",
    "field(",
    "field (",
)


def extract_sites(text: str) -> list[str]:
    """Return the sorted list of canonical raw-layout site descriptors in non-test code of `text`."""
    if not any(tok in text for tok in QUICK_TOKENS):
        return []
    c = strip_code(text)
    spans = test_spans(c)

    def in_test(pos: int) -> bool:
        return any(a <= pos < b for a, b in spans)

    sites: list[str] = []

    for m in PAT_SCALAR.finditer(c):
        if in_test(m.start()):
            continue
        fn = m.group(1)
        ty = " ".join((m.group(2) or "").split())
        args = extract_paren_args(c, m.end() - 1)
        if fn in ("scalar_field", "set_scalar_field", "set_scalar_at"):
            layout_args = args[:2]
        else:  # scalar_at(tag, objs, n, off)
            layout_args = args[:4]
        sig = f"{fn}<{ty}>({', '.join(layout_args)})" if ty else f"{fn}({', '.join(layout_args)})"
        sites.append(sig)

    for m in PAT_USIZE.finditer(c):
        if in_test(m.start()):
            continue
        fn = m.group(1)
        args = extract_paren_args(c, m.end() - 1)
        layout_args = args[:3] if fn == "usize_field" else args[:1]
        sites.append(f"{fn}({', '.join(layout_args)})")

    for m in PAT_OBJ_FIELD.finditer(c):
        if in_test(m.start()):
            continue
        args = extract_paren_args(c, m.end() - 1)
        sites.append(f"obj_field({', '.join(args[:3])})")

    for m in PAT_CTOR.finditer(c):
        if in_test(m.start()):
            continue
        fn = m.group(1)
        ty = " ".join((m.group(2) or "").split())
        args = extract_paren_args(c, m.end() - 1)
        if fn == "ctor" and len(args) >= 3:
            tag = normalize_index_expr(args[0])
            objs = normalize_array_arg(args[1])
            sc = normalize_index_expr(args[2])
            sig = f"ctor<{ty}>({tag}, {objs}, {sc})" if ty else f"ctor({tag}, {objs}, {sc})"
        else:
            sig = f"{fn}({', '.join(args)})"
        sites.append(sig)

    for m in PAT_NUM_OBJS.finditer(c):
        if in_test(m.start()):
            continue
        sites.append(f"num_objs {m.group(1)} {m.group(2)}")

    for m in PAT_FIELD.finditer(c):
        if in_test(m.start()):
            continue
        fn = m.group(1)
        args = extract_paren_args(c, m.end() - 1)
        if not args:
            continue
        if fn == "field":
            if len(args) == 1 and PAT_IDX_ONLY.match(args[0]):
                sites.append(f"field({args[0]})")
            elif len(args) == 2 and not args[0].startswith('"') and PAT_IDX_ONLY.match(args[1]):
                sites.append(f"field(_, {args[1]})")
        else:
            if PAT_IDX_ONLY.match(args[0]):
                sites.append(f"{fn}({args[0]})")

    sites.sort()
    return sites


def sites_digest(sites: list[str]) -> str:
    return short_hash("\n".join(sites))


def is_excluded_path(path: str) -> bool:
    if path in EXEMPT_FILES:
        return True
    if path.endswith(("_tests.rs", "/tests.rs")) or "/tests/" in path:
        return True
    return False


def git_show(rev: str, path: str) -> str:
    return subprocess.run(
        ["git", "show", f"{rev}:{path}"],
        capture_output=True, text=True, check=True,
    ).stdout


def load_sources(rev: str | None) -> tuple[str, str, str, str, dict[str, str]]:
    """Return `(toolchain, views_list_text, views_rs_text, table_text, rust_files)` for `rev` or working tree."""
    if rev is None:
        tc = Path(TOOLCHAIN_FILE).read_text().strip()
        vl = Path(VIEWS_LIST).read_text()
        vr = Path(VIEWS_RS).read_text()
        tb = Path(TABLE).read_text() if Path(TABLE).is_file() else ""
        files: dict[str, str] = {}
        tracked = subprocess.run(
            ["git", "ls-files", "-z", *ROOTS],
            capture_output=True, text=True, check=True,
        ).stdout.split("\0")
        for f in sorted(tracked):
            if not f or not f.endswith(".rs") or is_excluded_path(f):
                continue
            p = Path(f)
            if p.is_file():
                files[f] = p.read_text(errors="replace")
        return tc, vl, vr, tb, files

    tc = git_show(rev, TOOLCHAIN_FILE).strip()
    vl = git_show(rev, VIEWS_LIST)
    vr = git_show(rev, VIEWS_RS)
    tb_proc = subprocess.run(["git", "show", f"{rev}:{TABLE}"], capture_output=True, text=True)
    tb = tb_proc.stdout if tb_proc.returncode == 0 else ""
    names = subprocess.run(
        ["git", "ls-tree", "-r", "-z", "--name-only", rev, "--", *ROOTS],
        capture_output=True, text=True, check=True,
    ).stdout.split("\0")
    rs_files = sorted(f for f in names if f.endswith(".rs") and not is_excluded_path(f))
    batch = subprocess.run(
        ["git", "cat-file", "--batch"],
        input="".join(f"{rev}:{f}\n" for f in rs_files).encode(),
        capture_output=True, check=True,
    ).stdout
    files = {}
    pos = 0
    for f in rs_files:
        header_end = batch.index(b"\n", pos)
        size = int(batch[pos:header_end].split()[2])
        files[f] = batch[header_end + 1:header_end + 1 + size].decode(errors="replace")
        pos = header_end + 1 + size + 1
    return tc, vl, vr, tb, files


def parse_views_list(text: str) -> list[tuple[str, str]]:
    """Return `(lean_name, rust_marker)` for every non-`Leap.*` stock type in `views.list`."""
    out: list[tuple[str, str]] = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        name = parts[0]
        if name.startswith(("Leap.", "LeapMeta.", "LeapServer.")):
            continue
        if "as" in parts:
            marker = parts[parts.index("as") + 1]
        else:
            cs = name.split(".")
            if cs[0] == "Lean" and len(cs) > 1:
                cs = cs[1:]
            marker = "".join(c[:1].upper() + c[1:] for c in cs)
        out.append((name, marker))
    return out


def parse_views_rs_shapes(text: str) -> tuple[dict[str, list[tuple[str, int, int, int]]], set[str]]:
    """Parse `impl Shape for <Marker>` constructor arms and `pub type <Marker>` aliases in `views.rs`."""
    shapes: dict[str, list[tuple[str, int, int, int]]] = {}
    for m in re.finditer(r"impl(?:<[^>]+>)?\s+Shape\s+for\s+(\w+)(?:<[^>]+>)?\s*\{(.*?)\n\}", text, re.S):
        marker, body = m.group(1), m.group(2)
        arms: list[tuple[str, int, int, int]] = []
        for s in re.finditer(r"Ctor::Scalar\((\d+)\)", body):
            arms.append(("scalar", int(s.group(1)), 0, 0))
        for h in re.finditer(
            r"Ctor::Heap\s*\{\s*tag:\s*(\d+),\s*objs:\s*(\d+),\s*size\s*\}\s*if\s*size\s*>=\s*(\d+)",
            body,
        ):
            arms.append(("heap", int(h.group(1)), int(h.group(2)), int(h.group(3))))
        shapes[marker] = sorted(arms)
    aliases = set(re.findall(r"^pub type (\w+)\b", text, re.M))
    return shapes, aliases


def format_layout_value(kind: str, spec: str) -> str:
    if kind == "TRIVIAL":
        return f"trivial:{spec}"
    if kind == "OK":
        return spec
    return "MISSING"


def parse_table(text: str) -> tuple[dict[str, str], list[tuple[str, list[str], str, str]], list[str]]:
    """Parse `bench/gate/lean-layouts.tsv` into `(type_rows, file_rows, errors)`."""
    type_rows: dict[str, str] = {}
    type_order: list[str] = []
    file_rows: list[tuple[str, list[str], str, str]] = []
    seen_files: set[str] = set()
    errors: list[str] = []
    seen_file_section = False

    for ln, raw in enumerate(text.splitlines(), 1):
        if not raw.strip() or raw.lstrip().startswith("#"):
            continue
        cols = raw.split("\t")
        kind = cols[0]
        if kind == "type":
            if seen_file_section:
                errors.append(f"{TABLE}:{ln}: `type` rows must precede `file` rows")
            if len(cols) != 3:
                errors.append(f"{TABLE}:{ln}: expected 3 columns for `type` row, got {len(cols)}")
                continue
            _, name, layout = cols
            if name in type_rows:
                errors.append(f"{TABLE}:{ln}: duplicate `type` row for {name}")
                continue
            type_rows[name] = layout
            type_order.append(name)
        elif kind == "file":
            seen_file_section = True
            if len(cols) != 5:
                errors.append(f"{TABLE}:{ln}: expected 5 columns for `file` row, got {len(cols)}")
                continue
            _, f, types_str, layout_h, sites_h = cols
            if f in seen_files:
                errors.append(f"{TABLE}:{ln}: duplicate `file` row for {f}")
                continue
            seen_files.add(f)
            if types_str == "-":
                types: list[str] = []
            else:
                types = [t.strip() for t in types_str.split(",") if t.strip()]
                if types != sorted(set(types)):
                    errors.append(f"{TABLE}:{ln}: TYPES for {f} must be sorted and unique")
            file_rows.append((f, types, layout_h, sites_h))
        else:
            errors.append(f"{TABLE}:{ln}: unknown row kind {kind!r} (expected `type` or `file`)")

    if type_order != sorted(type_order):
        errors.append(f"{TABLE}: `type` rows must be sorted by NAME")
    file_order = [r[0] for r in file_rows]
    if file_order != sorted(file_order):
        errors.append(f"{TABLE}: `file` rows must be sorted by PATH")
    return type_rows, file_rows, errors


def cache_dir() -> Path:
    base = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
    return base / "leap-gates" / "lean-layouts"


def parse_query_output(stdout: str) -> dict[str, tuple[str, str]]:
    out: dict[str, tuple[str, str]] = {}
    for line in stdout.splitlines():
        parts = line.split("\t")
        if len(parts) >= 2 and parts[0] in ("OK", "TRIVIAL", "MISSING"):
            out[parts[1]] = (parts[0], parts[2] if len(parts) >= 3 else "")
    return out


def query_lean_layouts(
    toolchain: str,
    type_names: list[str],
    cache_root: Path | None = None,
) -> dict[str, tuple[str, str]]:
    """Query stock Lean `toolchain` for `CtorLayout` of each name in `type_names`, caching the output.

    Returns `{name: (kind, spec)}` where `kind` is `"OK"`, `"TRIVIAL"`, or `"MISSING"`.
    """
    unique = sorted(set(type_names))
    if not unique:
        return {}

    ver_proc = subprocess.run(
        ["elan", "run", toolchain, "lean", "--version"],
        capture_output=True, text=True,
    )
    if ver_proc.returncode != 0:
        msg = (ver_proc.stderr or ver_proc.stdout).strip()
        raise RuntimeError(
            f"toolchain {toolchain} is not installed (install with `elan toolchain install {toolchain}`):\n{msg}"
        )
    lean_version = ver_proc.stdout.strip()

    key = hashlib.sha256(
        "\0".join([toolchain, lean_version, LEAN_QUERY_SRC, "\n".join(unique)]).encode("utf-8")
    ).hexdigest()[:24]
    cdir = cache_root if cache_root is not None else cache_dir()
    cache_file = cdir / f"{key}.tsv"
    if cache_file.is_file():
        return parse_query_output(cache_file.read_text())

    with tempfile.TemporaryDirectory(prefix="leap-layouts-") as td:
        lp = Path(td) / "query.lean"
        ip = Path(td) / "types.txt"
        lp.write_text(LEAN_QUERY_SRC)
        ip.write_text("\n".join(unique) + "\n")
        proc = subprocess.run(
            ["elan", "run", toolchain, "lean", "--run", str(lp), str(ip)],
            capture_output=True, text=True,
        )
        if proc.returncode != 0:
            msg = (proc.stderr or proc.stdout).strip()
            raise RuntimeError(f"lean --run failed for toolchain {toolchain}:\n{msg}")
        cdir.mkdir(parents=True, exist_ok=True)
        tmp = cdir / f".{key}.{os.getpid()}.tmp"
        tmp.write_text(proc.stdout)
        os.replace(tmp, cache_file)
        return parse_query_output(proc.stdout)


def layout_digest(types: list[str], lean_info: dict[str, tuple[str, str]]) -> str:
    if not types:
        return "-"
    lines = [f"{t}\t{lean_info[t][0]}\t{lean_info[t][1]}" for t in sorted(types)]
    return short_hash("\n".join(lines))


def compact_layout_summary(kind: str, spec: str) -> str:
    if kind == "MISSING":
        return "MISSING"
    if kind == "TRIVIAL":
        return f"trivial({spec})"
    parts = []
    for c in spec.split("|"):
        m = re.match(r"[^[]+\[([^;]+);", c)
        if m:
            parts.append(m.group(1))
    return "|".join(parts)


def expected_shape_arms(spec: str) -> list[tuple[str, int, int, int]]:
    arms: list[tuple[str, int, int, int]] = []
    for c in spec.split("|"):
        m = re.match(r"[^[]+\[(\d+):(\d+):(\d+):(\d+);", c)
        if not m:
            continue
        cidx, objs, usizes, ssize = map(int, m.groups())
        if objs == 0 and usizes == 0 and ssize == 0:
            arms.append(("scalar", cidx, 0, 0))
        else:
            arms.append(("heap", cidx, objs, 8 + 8 * (objs + usizes) + ssize))
    arms.sort()
    return arms


def check_all(
    toolchain: str,
    views_list_text: str,
    views_rs_text: str,
    table_text: str,
    rust_files: dict[str, str],
    lean_info: dict[str, tuple[str, str]],
) -> list[str]:
    """Run both `views.rs` and `lean-layouts.tsv` checks; return a list of human-readable errors."""
    errors: list[str] = []

    # 1. Check `views.rs` shapes against `views.list` and the target toolchain.
    views_entries = parse_views_list(views_list_text)
    shapes, aliases = parse_views_rs_shapes(views_rs_text)
    for name, marker in views_entries:
        kind, spec = lean_info.get(name, ("MISSING", ""))
        if kind == "MISSING":
            errors.append(f"views.list: {name} is not an inductive in {toolchain}")
        elif kind == "TRIVIAL":
            if marker not in aliases or marker in shapes:
                errors.append(
                    f"views.rs: {name} ({marker}) is a trivial structure in {toolchain}: "
                    f"regenerate views.rs with `lake exe leap-views ../lean-rt/src/views.list > ../lean-rt/src/views.rs` in leap/lean-meta"
                )
        else:
            exp = expected_shape_arms(spec)
            got = shapes.get(marker)
            if got != exp:
                errors.append(
                    f"views.rs: {name} ({marker}) Shape mismatch against {toolchain}: "
                    f"views.rs has {got}, toolchain has {exp}; regenerate with `lake exe leap-views` in leap/lean-meta"
                )

    # 2. Check hand-written raw layout sites against `bench/gate/lean-layouts.tsv`.
    type_rows, file_rows, parse_errs = parse_table(table_text)
    errors.extend(parse_errs)
    by_file = {f: (types, lh, sh) for f, types, lh, sh in file_rows}

    users_of_type: dict[str, list[str]] = {}
    for f, types, _, _ in file_rows:
        for t in types:
            if t != "?":
                users_of_type.setdefault(t, []).append(f)

    # 2a. Verify `type` rows: every referenced type exists, matches the toolchain, and has no unused rows.
    referenced_types = set(users_of_type)
    changed_types: set[str] = set()
    for t in sorted(referenced_types - set(type_rows)):
        files_str = ", ".join(users_of_type[t])
        errors.append(
            f"missing `type` row in {TABLE} for {t} (used by {files_str}): "
            f"audit those files against {toolchain}, then run `python3 -B bench/gate/lean-layouts.py seed`"
        )
        changed_types.add(t)
    for t in sorted(set(type_rows) - referenced_types):
        errors.append(f"unused `type` row in {TABLE}: {t} is not referenced by any `file` row (run `seed` to prune)")
    for t in sorted(referenced_types & set(type_rows)):
        kind, spec = lean_info.get(t, ("MISSING", ""))
        files_str = ", ".join(users_of_type[t])
        if kind == "MISSING":
            errors.append(
                f"{TABLE}: {t} (used by {files_str}) is unknown or not an inductive in {toolchain}: "
                f"update the affected files and TYPES lists, then run `python3 -B bench/gate/lean-layouts.py seed`"
            )
            changed_types.add(t)
            continue
        actual_val = format_layout_value(kind, spec)
        if type_rows[t] != actual_val:
            errors.append(
                f"layout changed for {t} against {toolchain} (used by {files_str}):\n"
                f"    table:     {type_rows[t]}\n"
                f"    toolchain: {actual_val}\n"
                f"    next: audit the raw accesses in those files against the new layout (prefer views.rs), "
                f"then run `python3 -B bench/gate/lean-layouts.py seed`"
            )
            changed_types.add(t)

    # 2b. Verify `file` rows against actual Rust raw layout sites and per-file layout digests.
    actual_sites: dict[str, list[str]] = {}
    for f, text in sorted(rust_files.items()):
        sites = extract_sites(text)
        if sites:
            actual_sites[f] = sites

    for f in sorted(set(actual_sites) - set(by_file)):
        sample = ", ".join(actual_sites[f][:4])
        more = f" (+{len(actual_sites[f]) - 4} more)" if len(actual_sites[f]) > 4 else ""
        errors.append(
            f"unregistered raw layout access in {f} ({len(actual_sites[f])} sites: {sample}{more}): "
            f"prefer generated typed views in views.rs (views.list); if raw access is unavoidable, audit it "
            f"against {toolchain}, add its Lean types to {TABLE}, and run `python3 -B bench/gate/lean-layouts.py seed`"
        )

    for f in sorted(set(by_file) - set(actual_sites)):
        errors.append(
            f"stale `file` row in {TABLE}: {f} has no remaining raw layout accesses "
            f"(run `python3 -B bench/gate/lean-layouts.py seed` to remove it)"
        )

    for f in sorted(set(actual_sites) & set(by_file)):
        types, rec_lh, rec_sh = by_file[f]
        if "?" in types:
            errors.append(
                f"{TABLE}: {f} has unaudited TYPES (`?`): name the Lean types whose layouts it assumes, "
                f"audit the raw accesses against {toolchain}, then run `python3 -B bench/gate/lean-layouts.py seed`"
            )
            continue
        cur_sh = sites_digest(actual_sites[f])
        if cur_sh != rec_sh:
            counts = Counter(actual_sites[f])
            sample = ", ".join(f"{k} x{v}" if v > 1 else k for k, v in sorted(counts.items())[:5])
            errors.append(
                f"raw layout sites changed in {f} (table {rec_sh} != code {cur_sh}; "
                f"{len(actual_sites[f])} sites, e.g. {sample}): prefer views.rs, or audit the changed raw accesses "
                f"against {toolchain} and then run `python3 -B bench/gate/lean-layouts.py seed`"
            )
        if any(t in changed_types for t in types):
            continue
        cur_lh = layout_digest(types, lean_info)
        if cur_lh != rec_lh:
            summaries = ", ".join(f"{t}={compact_layout_summary(*lean_info[t])}" for t in types)
            errors.append(
                f"file layout digest mismatch in {f} against {toolchain} (table {rec_lh} != toolchain {cur_lh}; "
                f"e.g. a cross-version merge): {summaries}; audit the raw accesses in {f} against these layouts "
                f"(prefer views.rs), then run `python3 -B bench/gate/lean-layouts.py seed`"
            )

    return errors


def render_table(
    type_rows: dict[str, str],
    file_rows: list[tuple[str, list[str], str, str]],
) -> str:
    lines = [TABLE_HEADER]
    for name in sorted(type_rows):
        lines.append(f"type\t{name}\t{type_rows[name]}\n")
    for f, types, lh, sh in sorted(file_rows, key=lambda r: r[0]):
        t_str = ",".join(sorted(set(types))) if types else "-"
        lines.append(f"file\t{f}\t{t_str}\t{lh}\t{sh}\n")
    return "".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify Lean constructor layouts assumed by leap's Rust code.")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p_check = sub.add_parser("check", help="Verify views.rs and bench/gate/lean-layouts.tsv against lean-toolchain.")
    p_check.add_argument("--worktree", action="store_true", help="Read files from the working tree instead of git REV.")
    p_check.add_argument("rev", nargs="?", default="HEAD", help="Git revision to check (default: HEAD).")
    sub.add_parser("seed", help="Update type rows and LAYOUT_HASH/SITES_HASH in bench/gate/lean-layouts.tsv from the working tree.")
    args = ap.parse_args(argv)

    if args.cmd == "seed":
        tc, _vl, _vr, tb, rust_files = load_sources(None)
        _old_types_tbl, old_file_rows, _ = parse_table(tb)
        old_types = {f: types for f, types, _, _ in old_file_rows}
        actual = {f: extract_sites(txt) for f, txt in sorted(rust_files.items())}
        actual = {f: s for f, s in actual.items() if s}
        all_types = sorted({t for f in actual for t in old_types.get(f, []) if t != "?"})
        lean_info = query_lean_layouts(tc, all_types)
        new_type_rows: dict[str, str] = {}
        for t in all_types:
            kind, spec = lean_info.get(t, ("MISSING", ""))
            new_type_rows[t] = format_layout_value(kind, spec)
        new_file_rows: list[tuple[str, list[str], str, str]] = []
        for f in sorted(actual):
            types = old_types.get(f, ["?"])
            if types == ["?"] or any(lean_info.get(t, ("MISSING", ""))[0] == "MISSING" for t in types):
                lh = "?"
            else:
                lh = layout_digest(types, lean_info)
            new_file_rows.append((f, types, lh, sites_digest(actual[f])))
        Path(TABLE).write_text(render_table(new_type_rows, new_file_rows))
        print(f"seeded {len(new_type_rows)} types and {len(new_file_rows)} files in {TABLE} against {tc}")
        return 0

    rev = None if args.worktree else args.rev
    tc, vl, vr, tb, rust_files = load_sources(rev)
    views_entries = parse_views_list(vl)
    type_rows, file_rows, _ = parse_table(tb)
    query_types = sorted(
        {name for name, _ in views_entries}
        | set(type_rows)
        | {t for _, types, _, _ in file_rows for t in types if t != "?"}
    )
    lean_info = query_lean_layouts(tc, query_types)
    errors = check_all(tc, vl, vr, tb, rust_files, lean_info)
    if errors:
        print(f"lean-layouts: {len(errors)} error(s) against {tc}:", file=sys.stderr)
        for e in errors:
            print(f"  {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
