#!/usr/bin/env python3
"""bench/gate/lean-h-abi.py: verify all three Leap runtime surfaces against Lean's `include/lean/lean.h`.

Checks a commit REV (or working tree with `--worktree`) across:
1. `leap-elab` C FFI ABI (`leap/lean-rt/src/capi.rs`):
   - Every `LEAN_EXPORT` function in `leap/lean-sysroot/include/lean/lean.h` called from any `static inline`
     wrapper in `lean.h` must be exported by `capi.rs` (no exclusions allowed).
   - Every other `LEAN_EXPORT` function in `lean.h` must be exported by `capi.rs` or listed in the explicit
     standalone-executable lifecycle table `STANDALONE_ONLY`.
   - Every `lean_*` export in `capi.rs` must exist in `lean.h` (no stale exports after a Lean upgrade).
2. Interpreter (`leap/lean-rt/src/externs.rs` + `leap/src/elab/lean_meta/externs.rs`):
   - When the commit's stock Lean toolchain is installed (mandatory under `--require-installed`), every
     `@[extern "lean_..."]` in stock's `src/lean/` naming a symbol declared in `lean.h` must be registered.
3. Standalone executables (`leap/lean-native/src/exe_lean_h.rs` + stock `libleanrt.a` / `libleancpp.a`):
   - Every `static inline` `lean.h` function targeted by a Lean `@[extern "lean_..."]` that is not defined in
     stock's `libleanrt.a` or `libleancpp.a` must be lowered by `exe_lean_h.rs`.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]

LEAN_H = "leap/lean-sysroot/include/lean/lean.h"
TOOLCHAIN = "leap/lean-meta/lean-toolchain"
CAPI_RS = "leap/lean-rt/src/capi.rs"
EXTERNS_RS = "leap/lean-rt/src/externs.rs"
META_EXTERNS_RS = "leap/src/elab/lean_meta/externs.rs"
EXE_LEAN_H_RS = "leap/lean-native/src/exe_lean_h.rs"

# Standalone-executable process lifecycle entrypoints in `lean.h` that C FFI libraries loaded into `leap-elab` do not
# call (`leap-elab` owns process initialization, teardown, and the task manager). Inline-called symbols may never appear
# here.
STANDALONE_ONLY: dict[str, str] = {
    "lean_init_task_manager": "standalone executable main() runtime initialization",
    "lean_init_task_manager_using": "standalone executable main() runtime initialization",
    "lean_finalize_task_manager": "standalone executable main() runtime teardown",
    "lean_finalize_for_exit_with_code": "standalone executable main() exit teardown",
    "lean_io_mark_end_initialization": "standalone executable main() init-phase marker",
    "lean_run_main": "standalone executable main() wrapper",
}


def read_blob(repo: Path, rev: str | None, rel: str) -> str:
    if rev is None:
        return (repo / rel).read_text(encoding="utf-8")
    r = subprocess.run(
        ["git", "-C", str(repo), "show", f"{rev}:{rel}"],
        capture_output=True, text=True, check=True,
    )
    return r.stdout


def strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


# Explicit ownership expectations for `lean.h` functions whose parameters are written as unannotated `lean_object *`
# instead of `lean_obj_arg` / `b_lean_obj_arg` (`"own"` -> `own(p)`, `"bor"` -> `bor(p)`/`opt_bor(p)`,
# `"raw"` -> raw pointer passed straight to allocator or `HostReq::Apply`, `None` -> non-object param).
UNANNOTATED_OBJ_OWNERSHIP: dict[str, tuple[str | None, ...]] = {
    "lean_panic_fn": ("own", "own"),
    "lean_panic_fn_borrowed": ("bor", "own"),
    "lean_free_object": ("raw",),
    "lean_dec_ref_cold": ("own",),
    "lean_inc_ref_huge_n": ("bor", None),
    "lean_mark_mt": ("bor",),
    "lean_mark_persistent": ("bor",),
    "lean_mark_persistent_shared": ("bor",),
    "lean_object_byte_size": ("bor",),
    "lean_object_data_byte_size": ("bor",),
    "lean_thunk_get_core": ("bor",),
    "lean_apply_n": ("raw", None, None),
    "lean_apply_m": ("raw", None, None),
    "lean_bignum_panic_out_of_memory": ("raw",),
    "lean_bignum_panic_invalid_numeral": ("raw",),
}


def split_top_level(text: str, sep: str = ",") -> list[str]:
    """Split `text` on `sep` at parenthesis/bracket/brace depth 0."""
    out: list[str] = []
    depth = 0
    start = 0
    for i, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == sep and depth == 0:
            out.append(text[start:i])
            start = i + 1
    out.append(text[start:])
    return out


def parse_lean_h_protos(text: str) -> dict[str, list[str]]:
    """Return `{symbol: [c_param_decl, ...]}` for every callable export prototype in `lean.h`."""
    clean = strip_c_comments(text)
    protos: dict[str, list[str]] = {}
    pat = re.compile(
        r"(?:\bLEAN_EXPORT\b[^;={]*?|(?:^|\n)\s*(?:extern\s+)?void\s+)\b(lean_[a-zA-Z0-9_]+)\s*\(",
    )
    for m in pat.finditer(clean):
        name = m.group(1)
        if name in protos:
            continue
        i = m.end()
        depth = 1
        while i < len(clean) and depth > 0:
            if clean[i] == "(":
                depth += 1
            elif clean[i] == ")":
                depth -= 1
            i += 1
        if depth != 0:
            continue
        rest = clean[i:].lstrip()
        if not rest.startswith(";"):
            continue
        arg_str = " ".join(clean[m.end() : i - 1].split())
        if arg_str in ("", "void"):
            protos[name] = []
        else:
            protos[name] = [p.strip() for p in split_top_level(arg_str, ",") if p.strip()]
    return protos


def expected_c_ownership(name: str, params: list[str]) -> list[str | None]:
    """Expected ownership mode per parameter (`'own'`, `'bor'`, `'raw'`, or `None` for non-objects)."""
    if name in UNANNOTATED_OBJ_OWNERSHIP:
        return list(UNANNOTATED_OBJ_OWNERSHIP[name])
    if re.fullmatch(r"lean_apply_([1-9]|1[0-6])", name):
        return ["raw"] * len(params)
    if name.startswith(("lean_nat_big_", "lean_int_big_")):
        return ["bor" if "lean_object" in p else None for p in params]
    out: list[str | None] = []
    for p in params:
        if re.search(r"\bb_lean_obj_arg\b", p):
            out.append("bor")
        elif re.search(r"\b(?:u_)?lean_obj_arg\b", p):
            out.append("own")
        elif "lean_object" in p and "**" not in p and "(*" not in p:
            out.append("unannotated")
        else:
            out.append(None)
    return out


def parse_lean_h(text: str) -> tuple[set[str], set[str], set[str]]:
    """Return `(exports, inlines, inline_called_exports)` from `lean.h`."""
    clean = strip_c_comments(text)
    exports = set(parse_lean_h_protos(text))
    inlines = set(re.findall(r"\bstatic\s+inline\b[^;={]*?\b(lean_[a-zA-Z0-9_]+)\s*\(", clean))
    inline_called: set[str] = set()
    for m in re.finditer(r"\bstatic\s+inline\b[^{;]*\{", clean):
        i = m.end() - 1
        depth = 0
        start = i
        while i < len(clean):
            ch = clean[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        body = clean[start : i + 1]
        for sym in re.findall(r"\b(lean_[a-zA-Z0-9_]+)\s*\(", body):
            if sym in exports:
                inline_called.add(sym)
    return exports, inlines, inline_called


def strip_rust_comments_and_tests(text: str) -> str:
    # Drop `#[cfg(test)] mod tests { ... }` tail before parsing exports.
    idx = text.find("#[cfg(test)]")
    if idx != -1:
        text = text[:idx]
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def parse_capi_sigs(capi_rs: str) -> dict[str, tuple[list[tuple[str, str]], str, str]]:
    """Return `{symbol: ([(param_name, param_ty), ...], body, kind)}` for every `lean_*` export in `capi.rs`."""
    code = strip_rust_comments_and_tests(capi_rs)
    sigs: dict[str, tuple[list[tuple[str, str]], str, str]] = {}

    def parse_rust_params(arg_str: str) -> list[tuple[str, str]]:
        params: list[tuple[str, str]] = []
        for p in split_top_level(arg_str, ","):
            p = p.strip()
            if not p:
                continue
            if ":" in p:
                nm, ty = p.split(":", 1)
                params.append((nm.strip(), ty.strip()))
            else:
                params.append((p, ""))
        return params

    # Direct `#[unsafe(no_mangle)] pub [unsafe] extern "C" fn lean_*`.
    for m in re.finditer(r'pub\s+(?:unsafe\s+)?extern\s+"C"\s+fn\s+(lean_[a-zA-Z0-9_]+)\s*\(([^)]*)\)[^{]*\{', code):
        name = m.group(1)
        i = m.end() - 1
        depth = 0
        start = i + 1
        while i < len(code):
            if code[i] == "{":
                depth += 1
            elif code[i] == "}":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        sigs[name] = (parse_rust_params(m.group(2)), code[start:i], "direct")

    # Declarative export macro blocks.
    for m in re.finditer(r"\b(capi_safe|capi_unsafe|capi_once_cold|lean_apply_fns)!\s*\{", code):
        kind = m.group(1)
        i = m.end() - 1
        depth = 0
        start = i + 1
        while i < len(code):
            if code[i] == "{":
                depth += 1
            elif code[i] == "}":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        block = code[start:i]
        for raw_item in split_top_level(block, ";"):
            item = raw_item.strip()
            if not item:
                continue
            hm = re.match(r"^(lean_[a-zA-Z0-9_]+)\s*\(([^)]*)\)(.*)$", item, re.S)
            if not hm:
                continue
            name, arg_str, tail = hm.group(1), hm.group(2), hm.group(3)
            if kind == "capi_once_cold":
                sigs[name] = ([("loc", "*mut T"), ("tok", "*mut OnceCell"), ("init", "fn")], "", kind)
            elif kind == "lean_apply_fns":
                args = [a.strip() for a in split_top_level(arg_str, ",") if a.strip()]
                sigs[name] = ([("f", "O"), *((a, "O") for a in args)], "", kind)
            else:
                body = tail.split("=>", 1)[1].strip() if "=>" in tail else ""
                sigs[name] = (parse_rust_params(arg_str), body, kind)
    return sigs


def parse_capi_exports(capi_rs: str) -> set[str]:
    """Extract every `lean_*` C ABI symbol exported by `leap/lean-rt/src/capi.rs`."""
    return set(parse_capi_sigs(capi_rs))


def parse_externs_registered(externs_rs: str, meta_externs_rs: str) -> set[str]:
    syms = set(re.findall(r'"(lean_[a-zA-Z0-9_]+)"', externs_rs))
    syms.update(re.findall(r'"(lean_[a-zA-Z0-9_]+)"', meta_externs_rs))
    return syms


def exe_lean_h_handles(exe_lean_h_rs: str, sym: str) -> bool:
    """Whether `exe_lean_h.rs`'s `emit_lean_h_inline` handles `static inline` symbol `sym`."""
    if f'"{sym}"' in exe_lean_h_rs:
        return True
    sections = [
        (r"^lean_(?:uint(?:8|16|32|64)|usize)_(.+)$", "fn emit_uint_inline", "fn emit_int_fixed_inline"),
        (r"^lean_(?:int(?:8|16|32|64)|isize)_(.+)$", "fn emit_int_fixed_inline", "fn emit_float_inline"),
        (r"^lean_float(?:32)?_(.+)$", "fn emit_float_inline", "fn emit_nat_inline"),
    ]
    for pat, start_marker, end_marker in sections:
        m = re.match(pat, sym)
        if not m:
            continue
        op = m.group(1)
        a = exe_lean_h_rs.find(start_marker)
        b = exe_lean_h_rs.find(end_marker, a) if a != -1 else -1
        if a != -1 and b != -1 and f'"{op}"' in exe_lean_h_rs[a:b]:
            return True
    return False


def elan_toolchain_dir(toolchain_str: str) -> Path | None:
    tc = toolchain_str.strip()
    if not tc:
        return None
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    # Elan escapes `/` as `--` and `:` as `---`.
    dir_name = tc.replace("/", "--").replace(":", "---")
    candidate = elan_home / "toolchains" / dir_name
    return candidate if candidate.is_dir() else None


def nm_defined_symbols(lib_path: Path) -> set[str]:
    if not lib_path.is_file():
        return set()
    out = subprocess.check_output(
        ["nm", "-g", "--defined-only", str(lib_path)],
        text=True, stderr=subprocess.DEVNULL,
    )
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in ("T", "W", "D", "B", "R"):
            syms.add(parts[2])
    return syms


def scan_stock_externs(src_lean_dir: Path, h_all: set[str]) -> set[str]:
    found: set[str] = set()
    for p in src_lean_dir.rglob("*.lean"):
        text = p.read_text(encoding="utf-8", errors="ignore")
        for m in re.finditer(r"@\[[^\]]*\bextern\b[^\]]*\]", text):
            for sym in re.findall(r'"(lean_[a-zA-Z0-9_]+)"', m.group(0)):
                if sym in h_all:
                    found.add(sym)
    return found


def check_capi_surface(lean_h: str, capi_rs: str) -> list[str]:
    errors: list[str] = []
    exports, _inlines, inline_called = parse_lean_h(lean_h)
    protos = parse_lean_h_protos(lean_h)
    capi_sigs = parse_capi_sigs(capi_rs)
    capi_syms = set(capi_sigs)

    # Inline-called LEAN_EXPORTs can never be excluded.
    bad_excluded = sorted(inline_called & set(STANDALONE_ONLY))
    if bad_excluded:
        errors.append(f"capi.rs: inline-called lean.h symbols may not be in STANDALONE_ONLY: {', '.join(bad_excluded)}")

    missing_inline = sorted(inline_called - capi_syms)
    if missing_inline:
        errors.append(
            f"capi.rs: missing {len(missing_inline)} LEAN_EXPORT symbol(s) called by static inline wrappers in lean.h:\n"
            + "\n".join(f"  - {s}" for s in missing_inline)
        )

    missing_direct = sorted((exports - inline_called - set(STANDALONE_ONLY)) - capi_syms)
    if missing_direct:
        errors.append(
            f"capi.rs: missing {len(missing_direct)} LEAN_EXPORT symbol(s) from lean.h:\n"
            + "\n".join(f"  - {s}" for s in missing_direct)
        )

    stale = sorted(capi_syms - exports)
    if stale:
        errors.append(
            f"capi.rs: {len(stale)} exported lean_* symbol(s) not declared LEAN_EXPORT in lean.h:\n"
            + "\n".join(f"  - {s}" for s in stale)
        )

    # Verify arity and object-parameter ownership (`own` vs `bor`/`opt_bor`) for every matched export.
    sig_errors: list[str] = []
    for sym in sorted(capi_syms & exports):
        c_params = protos[sym]
        r_params, body, kind = capi_sigs[sym]
        if len(c_params) != len(r_params):
            sig_errors.append(f"{sym}: arity mismatch (lean.h has {len(c_params)}, capi.rs has {len(r_params)})")
            continue
        if kind in ("capi_once_cold", "lean_apply_fns"):
            continue
        expected = expected_c_ownership(sym, c_params)
        for i, (exp, (rname, _rty)) in enumerate(zip(expected, r_params)):
            if exp is None or exp == "raw":
                continue
            if exp == "unannotated":
                sig_errors.append(
                    f"{sym} arg {i} ({rname}): unannotated `lean_object *` in lean.h; add to UNANNOTATED_OBJ_OWNERSHIP"
                )
                continue
            uses_own = bool(re.search(rf"\bown(?:::<[^>]+>)?\s*\(\s*{re.escape(rname)}\s*\)", body))
            uses_bor = bool(re.search(rf"\b(?:opt_)?bor(?:::<[^>]+>)?\s*\(\s*{re.escape(rname)}\s*\)", body))
            if exp == "own" and (not uses_own or uses_bor):
                sig_errors.append(f"{sym} arg {i} ({rname}): lean.h takes owned `{c_params[i]}` but capi.rs does not use `own({rname})`")
            elif exp == "bor" and (not uses_bor or uses_own):
                sig_errors.append(f"{sym} arg {i} ({rname}): lean.h takes borrowed `{c_params[i]}` but capi.rs does not use `bor({rname})`")
    if sig_errors:
        errors.append(
            f"capi.rs: {len(sig_errors)} signature/ownership mismatch(es) against lean.h:\n"
            + "\n".join(f"  - {e}" for e in sig_errors)
        )
    return errors


def check_stock_surfaces(
    lean_h: str,
    externs_rs: str,
    meta_externs_rs: str,
    exe_lean_h_rs: str,
    tc_dir: Path,
) -> list[str]:
    errors: list[str] = []
    exports, inlines, _ = parse_lean_h(lean_h)
    h_all = exports | inlines
    src_dir = tc_dir / "src" / "lean"
    if not src_dir.is_dir():
        return [f"stock toolchain missing src/lean directory: {src_dir}"]

    src_externs = scan_stock_externs(src_dir, h_all)
    registered = parse_externs_registered(externs_rs, meta_externs_rs)
    missing_interp = sorted(src_externs - registered)
    if missing_interp:
        errors.append(
            f"externs.rs: missing {len(missing_interp)} @[extern] symbol(s) declared in lean.h:\n"
            + "\n".join(f"  - {s}" for s in missing_interp)
        )

    lib_dir = tc_dir / "lib" / "lean"
    lib_syms = nm_defined_symbols(lib_dir / "libleanrt.a") | nm_defined_symbols(lib_dir / "libleancpp.a")
    inline_only = sorted(s for s in (src_externs & inlines) if s not in lib_syms)
    missing_exe = [s for s in inline_only if not exe_lean_h_handles(exe_lean_h_rs, s)]
    if missing_exe:
        errors.append(
            f"exe_lean_h.rs: missing {len(missing_exe)} static-inline @[extern] symbol(s) not in libleanrt.a:\n"
            + "\n".join(f"  - {s}" for s in missing_exe)
        )
    return errors


def check_commit(repo: Path, rev: str | None, require_installed: bool) -> list[str]:
    lean_h = read_blob(repo, rev, LEAN_H)
    capi_rs = read_blob(repo, rev, CAPI_RS)
    errors = check_capi_surface(lean_h, capi_rs)

    tc_str = read_blob(repo, rev, TOOLCHAIN).strip()
    tc_dir = elan_toolchain_dir(tc_str)
    if tc_dir is None:
        if require_installed:
            errors.append(f"stock toolchain '{tc_str}' is not installed under ELAN_HOME (required by --require-installed)")
        else:
            print(f"lean-h-abi: notice: stock toolchain '{tc_str}' not installed; skipped interpreter/exe @[extern] scan", file=sys.stderr)
        return errors

    externs_rs = read_blob(repo, rev, EXTERNS_RS)
    meta_externs_rs = read_blob(repo, rev, META_EXTERNS_RS)
    exe_lean_h_rs = read_blob(repo, rev, EXE_LEAN_H_RS)
    errors.extend(check_stock_surfaces(lean_h, externs_rs, meta_externs_rs, exe_lean_h_rs, tc_dir))
    return errors


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("rev", nargs="?", default=None, help="git revision to inspect (omit with --worktree)")
    p.add_argument("--worktree", action="store_true", help="inspect the working tree instead of a git commit")
    p.add_argument("--require-installed", action="store_true", help="fail if the pinned stock Lean toolchain is not installed")
    p.add_argument("--repo", type=Path, default=ROOT, help="repository root")
    args = p.parse_args(argv)
    rev = None if args.worktree else (args.rev or "HEAD")
    errors = check_commit(args.repo, rev, args.require_installed)
    if errors:
        for e in errors:
            print(e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
