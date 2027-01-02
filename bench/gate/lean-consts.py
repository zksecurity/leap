#!/usr/bin/env python3
"""bench/gate/lean-consts.py: verify that Lean constant names referenced in leap's Rust code exist in the
target Lean toolchain (`leap/lean-meta/lean-toolchain`).

Catches cross-version merges and typos where Rust code names a Lean constant (such as `Nat.hasNotBit` on
Lean 4.38, `Grind.nestedProof` instead of `Lean.Grind.nestedProof`, or `Lean.TrailingParserDescr.trailingNode`
instead of `Lean.ParserDescr.trailingNode`) that does not exist in the toolchain the branch targets.

Usage:
  bench/gate/lean-consts.py [--worktree] [REV]

Scans every qualified-name-shaped string literal (`Foo.bar`, `_private.Foo.0.bar`) across all non-test `.rs`
files under `leap/src`, `leap/lean-rt/src`, and `leap/lean-native/src`, plus single-component names in
`leap/src/known.rs`, `leap/src/elab/sym/names.rs`, direct constant-building helpers, and `omega_tac.rs`
proof helpers. Every extracted name is checked in one `lean --run` invocation against `Init`, `Std`, `Lean`,
and `Lake` (`importAll := true`, `loadExts := true`): constants, unmangled private constants, module names,
compiled IR declarations, persistent environment extensions, registered options and trace classes, constant
namespaces, and `Lean.Parser.*` names.

Limits (what this check does not inspect):
- Single-component string literals outside `known.rs`, `sym/names.rs`, and the direct constant-builder helpers
  (such as `m.n("HEq")`, skipped to avoid local binder names like `m.n("x")`).
- Names under `Leap.*`, `LeapMeta.*`, `LeapServer.*`, and `_private.LeapMeta.*` (verified separately by
  `calls-check.py` and `registrations_bind_toolchain_functions`).
- Generated `lean-rt` registration files (`externs.rs`, `views.rs`, `overrides.rs`, `calls.rs`), covered by
  `registrations_bind_toolchain_functions` and `calls-check.py`.
- File names ending in common extensions (`.lean`, `.olean`, `.o`, etc.) and the first display-name argument
  of `config_eval.rs`'s `.qg(k, display, full)`.
- Because a name is accepted if it appears in any of the checked Lean namespaces (constants, unmangled private
  constants, modules, IR declarations, environment extensions, options/trace classes, constant namespaces, or
  `Lean.Parser.*`), a removed constant whose name still exists in another of those sets (such as a namespace or
  unmangled private name) is not flagged.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOTS = ("leap/src", "leap/lean-rt/src", "leap/lean-native/src")
TOOLCHAIN_FILE = "leap/lean-meta/lean-toolchain"
KNOWN_NAMES_FILES = frozenset({"leap/src/known.rs", "leap/src/elab/sym/names.rs"})
OMEGA_FILE = "leap/src/elab/omega_tac.rs"

# Generated `lean-rt` files covered by `registrations_bind_toolchain_functions`/`calls-check.py`, plus test-only files.
EXCLUDED_FILES = frozenset({
    "leap/lean-rt/src/externs.rs",
    "leap/lean-rt/src/views.rs",
    "leap/lean-rt/src/overrides.rs",
    "leap/lean-rt/src/calls.rs",
    "leap/src/build/format_fixtures.rs",
})

FILE_EXTS = (
    ".lean", ".olean", ".ilean", ".o", ".a", ".so", ".rs", ".c", ".h",
    ".py", ".sh", ".json", ".toml", ".txt", ".md",
)

# Direct constant-constructing helpers whose first string argument is always a Lean constant (including 1-segment names).
DIRECT_CONST_FNS = (
    "mk_const_app", "const_app", "capp", "cnst_app", "app_opt_m", "mk_app_m",
    "app_named", "cnst_named", "cnst0", "cid", "mk_ext", "explicit",
)
# Omega proof-building helpers (`omega_tac.rs`'s `oname`): try `Lean.Omega.{s}`, `Lean.Omega.Constraint.{s}`, `{s}`.
OMEGA_CONST_FNS = ("oapp", "oapp_l", "oc")

# Every qualified Lean-name-shaped string literal in non-test Rust code.
PAT_QUAL_STR = re.compile(r'"((?:[A-Z][A-Za-z0-9_\']*|_private)(?:\.[A-Za-z0-9_\'?]+)+)"')
PAT_DIRECT = re.compile(rf'(?:\.|::|\b)(?:{"|".join(DIRECT_CONST_FNS)})\s*\(\s*"([^"]+)"')
PAT_OMEGA = re.compile(rf'(?:\.|::|\b)(?:{"|".join(OMEGA_CONST_FNS)})\s*\(\s*"([^"]+)"')
PAT_NAME_TABLE = re.compile(r'^\s*[a-z0-9_]+\s*=\s*"([A-Z][A-Za-z0-9_.]*)"\s*,', re.M)
PAT_QG_DISPLAY = re.compile(r'\.qg\s*\([^,\n]+,\s*"([^"]+)"')

# Non-constant qualified strings intentionally present in non-test Rust (error labels, syntax kinds, RPC names).
# Every entry must stay referenced in the scanned sources (stale entries fail the check).
NON_CONST_NAMES: dict[str, str] = {
    # Error-context path labels in leap/src/build/leanchecker_stream.rs and olean_safe.rs.
    "ConstantInfo.val": "error path label in leanchecker_stream.rs",
    "Expr.app.arg": "error path label in leanchecker_stream.rs",
    "Expr.app.fn": "error path label in leanchecker_stream.rs",
    "Expr.binder.body": "error path label in leanchecker_stream.rs",
    "Expr.binder.ty": "error path label in leanchecker_stream.rs",
    "Expr.forallE.body": "error path label in leanchecker_stream.rs",
    "Expr.forallE.ty": "error path label in leanchecker_stream.rs",
    "Expr.lam.body": "error path label in leanchecker_stream.rs",
    "Expr.lam.ty": "error path label in leanchecker_stream.rs",
    "Expr.letE.body": "error path label in leanchecker_stream.rs",
    "Expr.letE.ty": "error path label in leanchecker_stream.rs",
    "Expr.letE.val": "error path label in leanchecker_stream.rs",
    "Expr.lit.val": "error path label in leanchecker_stream.rs",
    "Expr.mdata.expr": "error path label in leanchecker_stream.rs",
    "Expr.proj.struct": "error path label in leanchecker_stream.rs",
    "Lean.Expr.binder": "error path label in leanchecker_stream.rs",
    "ModuleData.constants": "error path label in olean_safe.rs",
    "ModuleData.imports": "error path label in olean_safe.rs",
    # Synthetic syntax node kinds (quoted names in Lean, not constants).
    "Lean.Parser.Command.noncomputableSection": "syntax node kind in kinds.rs/syntax_cmds/check.rs",
    "Lean.Parser.Term.havePatDecl": "syntax node kind in tactic.rs",
    "Lean.Parser.Term.identProj": "synthetic SyntaxNodeKind (identProjKind) in kinds.rs",
    # Other non-constant qualified identifiers.
    "Elab.synthPlaceholder": "ErrorName tag in log.rs",
    "Lean.Widget.getInteractiveDiagnostics": "LSP RPC method name in lsp_env.rs",
    "Nat.compare_eq_eq.mp": "dotted syntax identifier for Pre::Decl(Nat.compare_eq_eq, [mp]) in deriving.rs",
    "Simp.isSimproc": "IO context label in lean_meta/simp.rs",
    "Tactic.unsolvedGoals": "ErrorName tag in log.rs/recover.rs",
    "TheoremVal.toConstantVal": "expect message in terms/levels.rs",
    "WellFounded.Nat.Fix": "upstream Lean typo in Lean/Meta/Tactic/FunInd.lean:866, matched in fun_ind.rs",
}

LEAN_CHECKER_SRC = """import Lean
open Lean in
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `Init, importAll := true },
    { module := `Std, importAll := true },
    { module := `Lean, importAll := true },
    { module := `Lake, importAll := true }
  ] {} (loadExts := true)
  let modSet : NameHashSet := env.header.moduleNames.foldl (fun s m => s.insert m) {}
  let mut nsSet : NameHashSet := {}
  let mut privShort : NameHashSet := {}
  for (n, _) in env.constants.map₁ do
    let mut p := n.getPrefix
    while !p.isAnonymous && !nsSet.contains p do
      nsSet := nsSet.insert p
      p := p.getPrefix
    if isPrivateName n then
      privShort := privShort.insert (privateToUserName n)
  let optDecls ← getOptionDecls
  let exts ← persistentEnvExtensionsRef.get
  let extSet : NameHashSet := exts.foldl (fun s e => s.insert e.name) {}
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\\n" do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let n := (s.splitOn ".").foldl (fun acc p =>
      match p.toNat? with
      | some k => Name.mkNum acc k
      | none => Name.mkStr acc p) Name.anonymous
    if env.contains n
      || privShort.contains n
      || modSet.contains n
      || (Lean.IR.findEnvDecl env n).isSome
      || extSet.contains n
      || optDecls.contains n
      || optDecls.contains (`trace ++ n)
      || nsSet.contains n
      || env.contains (`Lean.Parser ++ n)
    then
      continue
    IO.println s
"""


@dataclass(frozen=True)
class Site:
    path: str
    line: int
    raw: str
    candidates: tuple[str, ...]


def is_tracked_rs(path: str) -> bool:
    return (
        path.endswith(".rs")
        and any(path.startswith(root + "/") for root in ROOTS)
        and path not in EXCLUDED_FILES
        and not path.endswith("_tests.rs")
        and not path.endswith("/tests.rs")
        and "/tests/" not in path
    )


def _skip_rust_literal(src: str, i: int) -> int | None:
    """If `src[i:]` starts a Rust string, raw string, byte string, or char literal, return the index after it."""
    n = len(src)
    ch = src[i]
    if ch in ("r", "b", "c") and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
        j = i
        if ch in ("b", "c") and j + 1 < n and src[j + 1] == "r":
            j += 2
        elif ch == "r":
            j += 1
        elif ch in ("b", "c") and j + 1 < n and src[j + 1] == '"':
            j += 2
            while j < n:
                if src[j] == "\\":
                    j += 2
                elif src[j] == '"':
                    return j + 1
                else:
                    j += 1
            return n
        elif ch == "b" and j + 1 < n and src[j + 1] == "'":
            j += 2
            if j < n and src[j] == "\\":
                j += 2
                while j < n and src[j] != "'":
                    j += 1
                return min(n, j + 1)
            if j + 1 < n and src[j + 1] == "'":
                return j + 2
            return None
        else:
            return None
        hashes = 0
        while j < n and src[j] == "#":
            hashes += 1
            j += 1
        if j < n and src[j] == '"':
            close = '"' + "#" * hashes
            end = src.find(close, j + 1)
            return n if end == -1 else end + len(close)
        return None
    if ch == '"':
        j = i + 1
        while j < n:
            if src[j] == "\\":
                j += 2
            elif src[j] == '"':
                return j + 1
            else:
                j += 1
        return n
    if ch == "'" and i + 2 < n:
        if src[i + 1] == "\\":
            j = i + 2
            while j < n and src[j] != "'" and src[j] != "\n":
                j += 1
            if j < n and src[j] == "'":
                return j + 1
        elif src[i + 1] != "'" and src[i + 2] == "'":
            return i + 3
    return None


def strip_comments_and_cfg_tests(src: str) -> str:
    """Replace Rust comments and `#[cfg(test)]` items with spaces/newlines while preserving line numbers."""
    n = len(src)
    out = list(src)

    def blank(a: int, b: int) -> None:
        for idx in range(a, b):
            if out[idx] != "\n":
                out[idx] = " "

    i = 0
    while i < n:
        ch = src[i]
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            start = i
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            blank(start, i)
        elif ch == "/" and i + 1 < n and src[i + 1] == "*":
            start = i
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            blank(start, i)
        elif (lit_end := _skip_rust_literal(src, i)) is not None:
            i = lit_end
        else:
            i += 1

    cleaned = "".join(out)

    cfg_re = re.compile(r"#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]")
    pos = 0
    while True:
        m = cfg_re.search(cleaned, pos)
        if not m:
            break
        start = m.start()
        j = m.end()
        while j < n:
            while j < n and cleaned[j].isspace():
                j += 1
            if j < n and cleaned[j] == "#":
                k = j + 1
                while k < n and cleaned[k].isspace():
                    k += 1
                if k < n and cleaned[k] == "[":
                    depth = 1
                    k += 1
                    while k < n and depth > 0:
                        if (lit_end := _skip_rust_literal(cleaned, k)) is not None:
                            k = lit_end
                            continue
                        if cleaned[k] == "[":
                            depth += 1
                        elif cleaned[k] == "]":
                            depth -= 1
                        k += 1
                    j = k
                    continue
            break
        depth = 0
        saw_brace = False
        while j < n:
            if (lit_end := _skip_rust_literal(cleaned, j)) is not None:
                j = lit_end
                continue
            ch = cleaned[j]
            if ch == "{":
                depth += 1
                saw_brace = True
            elif ch == "}":
                depth -= 1
                if saw_brace and depth == 0:
                    j += 1
                    break
            elif ch == ";" and not saw_brace:
                j += 1
                break
            j += 1
        blank(start, j)
        pos = j

    return "".join(out)


def extract_sites(path: str, src: str) -> list[Site]:
    """Extract constant-name reference sites from one Rust source file."""
    cleaned = strip_comments_and_cfg_tests(src)
    qg_spans = {(m.start(1), m.end(1)) for m in PAT_QG_DISPLAY.finditer(cleaned)}
    seen_spans: set[tuple[int, int]] = set()
    sites: list[Site] = []

    def add(span: tuple[int, int], raw: str, candidates: tuple[str, ...]) -> None:
        if span in seen_spans or span in qg_spans:
            return
        if raw.startswith(("Leap.", "LeapMeta.", "LeapServer.", "_private.LeapMeta.")):
            return
        if raw.endswith(FILE_EXTS):
            return
        seen_spans.add(span)
        line = cleaned.count("\n", 0, span[0]) + 1
        sites.append(Site(path=path, line=line, raw=raw, candidates=candidates))

    # 1. Omega helpers (`oapp`/`oapp_l`/`oc`) first so their 3-candidate resolution claims their literal spans.
    for m in PAT_OMEGA.finditer(cleaned):
        raw = m.group(1)
        add((m.start(1), m.end(1)), raw, (f"Lean.Omega.{raw}", f"Lean.Omega.Constraint.{raw}", raw))

    # 2. Direct constant-building helpers (also covers single-component names like `"Nat"`, `"HEq"`).
    for m in PAT_DIRECT.finditer(cleaned):
        raw = m.group(1)
        add((m.start(1), m.end(1)), raw, (raw,))

    # 3. `known.rs` and `sym/names.rs` tables (also covers single-component names).
    if path in KNOWN_NAMES_FILES:
        for m in PAT_NAME_TABLE.finditer(cleaned):
            raw = m.group(1)
            add((m.start(1), m.end(1)), raw, (raw,))

    # 4. Every remaining qualified-name-shaped string literal in the file.
    for m in PAT_QUAL_STR.finditer(cleaned):
        raw = m.group(1)
        cands = (
            (f"Lean.Omega.{raw}", f"Lean.Omega.Constraint.{raw}", raw)
            if path == OMEGA_FILE
            else (raw,)
        )
        add((m.start(1), m.end(1)), raw, cands)

    return sites


def repo_root(cwd: Path | None = None) -> Path:
    out = subprocess.check_output(
        ["git", "rev-parse", "--show-toplevel"], cwd=cwd, text=True
    ).strip()
    return Path(out)


def read_sources_git(rev: str, cwd: Path) -> tuple[str, dict[str, str]]:
    toolchain = subprocess.check_output(
        ["git", "show", f"{rev}:{TOOLCHAIN_FILE}"], cwd=cwd, text=True
    ).strip()
    paths = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", rev, "--", *ROOTS], cwd=cwd, text=True
    ).splitlines()
    tracked = [p for p in paths if is_tracked_rs(p)]
    if not tracked:
        return toolchain, {}
    proc = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=cwd,
        input="".join(f"{rev}:{p}\n" for p in tracked).encode("utf-8"),
        stdout=subprocess.PIPE,
        check=True,
    )
    buf = proc.stdout
    pos = 0
    blobs: dict[str, str] = {}
    for p in tracked:
        nl = buf.index(b"\n", pos)
        header = buf[pos:nl].decode("utf-8")
        pos = nl + 1
        parts = header.split()
        if len(parts) >= 3 and parts[1] == "blob":
            size = int(parts[2])
            blobs[p] = buf[pos : pos + size].decode("utf-8", errors="replace")
            pos += size + 1
    return toolchain, blobs


def read_sources_worktree(root: Path) -> tuple[str, dict[str, str]]:
    toolchain = (root / TOOLCHAIN_FILE).read_text(encoding="utf-8").strip()
    blobs: dict[str, str] = {}
    for sub in ROOTS:
        base = root / sub
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*.rs")):
            rel = p.relative_to(root).as_posix()
            if is_tracked_rs(rel):
                blobs[rel] = p.read_text(encoding="utf-8", errors="replace")
    return toolchain, blobs


def elan_toolchain_dir(toolchain_str: str) -> Path | None:
    tc = toolchain_str.strip()
    if not tc:
        return None
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    dir_name = tc.replace("/", "--").replace(":", "---")
    candidate = elan_home / "toolchains" / dir_name
    return candidate if candidate.is_dir() else None


def query_missing_in_toolchain(tc_dir: Path, names: list[str]) -> set[str]:
    if not names:
        return set()
    lean_bin = tc_dir / "bin" / "lean"
    env = dict(os.environ)
    env["LEAN_SYSROOT"] = str(tc_dir)
    env["PATH"] = f"{tc_dir / 'bin'}:{env.get('PATH', '')}"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as tf:
        tf.write(LEAN_CHECKER_SRC)
        script_path = Path(tf.name)
    try:
        res = subprocess.run(
            [str(lean_bin), "--run", str(script_path)],
            input="\n".join(names) + "\n",
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
        )
    finally:
        script_path.unlink(missing_ok=True)
    if res.returncode != 0:
        raise RuntimeError(
            f"{lean_bin} --run exited {res.returncode}:\n{res.stderr.strip()}"
        )
    return {line.strip() for line in res.stdout.splitlines() if line.strip()}


def check_sites(
    sites: list[Site],
    missing_names: set[str],
    allowlist: dict[str, str] = NON_CONST_NAMES,
) -> tuple[list[Site], list[str]]:
    """Return `(unresolved_sites, stale_allowlist_entries)`."""
    referenced_raws = {s.raw for s in sites}
    stale = sorted(name for name in allowlist if name not in referenced_raws)
    unresolved: list[Site] = []
    for site in sites:
        if site.raw in allowlist:
            continue
        if all(cand in missing_names for cand in site.candidates):
            unresolved.append(site)
    return unresolved, stale


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rev", nargs="?", default="HEAD", help="Git revision to inspect (default: HEAD)")
    parser.add_argument("--worktree", action="store_true", help="Inspect working tree instead of git revision")
    args = parser.parse_args(argv)

    root = repo_root()
    if args.worktree:
        toolchain, blobs = read_sources_worktree(root)
    else:
        toolchain, blobs = read_sources_git(args.rev, root)

    tc_dir = elan_toolchain_dir(toolchain)
    if tc_dir is None:
        print(
            f"lean-consts: stock Lean toolchain '{toolchain}' is not installed under ELAN_HOME",
            file=sys.stderr,
        )
        return 1

    sites: list[Site] = []
    for path in sorted(blobs):
        sites.extend(extract_sites(path, blobs[path]))

    all_candidates = sorted({c for s in sites for c in s.candidates if s.raw not in NON_CONST_NAMES})
    missing_names = query_missing_in_toolchain(tc_dir, all_candidates)
    unresolved, stale = check_sites(sites, missing_names)

    if unresolved:
        print(
            f"lean-consts: {len(unresolved)} Rust reference(s) to Lean constants missing from '{toolchain}':",
            file=sys.stderr,
        )
        for s in sorted(unresolved, key=lambda x: (x.raw, x.path, x.line)):
            print(f"  {s.path}:{s.line}: {s.raw}", file=sys.stderr)
    if stale:
        print(
            f"lean-consts: {len(stale)} stale entry(ies) in NON_CONST_NAMES (remove them):",
            file=sys.stderr,
        )
        for name in stale:
            print(f"  {name}", file=sys.stderr)
    return 1 if (unresolved or stale) else 0


if __name__ == "__main__":
    sys.exit(main())
