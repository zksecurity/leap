#!/usr/bin/env python3
"""Verify that every external type and function in the raw Aeneas templates
(`TypesExternal_Template.lean`, `FunsExternal_Template.lean`) is linked with the
same fully qualified name AND exact Lean type in `KernelModel.*` or
`Kernel.{TypesExternal,FunsExternal}.lean`, and print SHA-256 digests.

With `--emit-lean-check <path>`, emits a Lean file containing one
`example : <template type> := @<name>` per template declaration so Lean's
typechecker verifies every signature (including unreachable definitions and
universe levels), not just names.
"""
import argparse
import hashlib
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
GEN = ROOT / "generated" / "Kernel"
MODELS = ROOT / "models" / "KernelModel"


def sha256(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments (nesting-aware) and line comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if i + 1 < n and src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif i + 1 < n and src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            i += 1
            continue
        if src[i] == '"':
            in_str = True
            out.append(src[i])
            i += 1
        elif i + 1 < n and src[i : i + 2] == "/-":
            depth = 1
            i += 2
        elif i + 1 < n and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def parse_template_decls(path: pathlib.Path) -> tuple[list[tuple[str, str]], list[str]]:
    """Parse raw Aeneas template file into:
      - list of `(name, signature_after_name)` for each `axiom`
      - list of `name` for each `axiom_closure_mono <name>`
    """
    src = strip_lean_comments(path.read_text())
    lines = src.splitlines()
    axioms: list[tuple[str, str]] = []
    monos: list[str] = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        m_mono = re.match(r"^axiom_closure_mono\s+([A-Za-z0-9_.\u00ab\u00bb']+)", line)
        if m_mono:
            monos.append(m_mono.group(1))
            i += 1
            continue
        if re.match(r"^axiom\b", line):
            buf = [line]
            i += 1
            while i < n:
                nxt = lines[i]
                if not nxt.strip():
                    break
                if re.match(r"^(?:@\[|axiom\b|axiom_closure_mono\b|end\b|namespace\b)", nxt):
                    break
                buf.append(nxt)
                i += 1
            decl_text = " ".join(s.strip() for s in buf)
            m = re.match(r"^axiom\s+([A-Za-z0-9_.\u00ab\u00bb']+)\s+(.*)$", decl_text)
            if not m:
                raise SystemExit(f"Failed to parse template axiom in {path}: {decl_text!r}")
            axioms.append((m.group(1), m.group(2).strip()))
            continue
        i += 1
    return axioms, monos


def parse_template_axioms(path: pathlib.Path) -> list[str]:
    axioms, _ = parse_template_decls(path)
    return list(dict.fromkeys(name for name, _ in axioms))


def parse_template_closure_monos(path: pathlib.Path) -> list[str]:
    _, monos = parse_template_decls(path)
    return list(dict.fromkeys(monos))


def parse_defined_names(paths: list[pathlib.Path]) -> dict[str, tuple[str, str]]:
    """Returns map: exact_qualified_name -> (kind, file_relpath).
    Comment-stripped; tracks namespace stack without bare-name aliasing."""
    out: dict[str, tuple[str, str]] = {}
    for p in paths:
        rel = str(p.relative_to(ROOT))
        src = strip_lean_comments(p.read_text())
        ns: list[str] = []
        lines = src.splitlines()
        i = 0
        while i < len(lines):
            line = lines[i]
            m = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
            if m:
                ns.append(m.group(1))
                i += 1
                continue
            m = re.match(r"^end\s+([A-Za-z0-9_.]+)", line)
            if m and ns:
                ns.pop()
                i += 1
                continue
            m = re.match(
                r"^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
                r"(axiom|opaque|def|abbrev|structure|inductive)\s*$",
                line,
            )
            if m and i + 1 < len(lines):
                m2 = re.match(r"^\s*([A-Za-z0-9_.\u00ab\u00bb']+)", lines[i + 1])
                if m2:
                    kind, name = m.group(1), m2.group(1)
                    qname = ".".join(ns + [name]) if ns else name
                    out[qname] = (kind, rel)
                    i += 2
                    continue
            m = re.match(
                r"^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
                r"(axiom|opaque|def|abbrev|structure|inductive)\s+([A-Za-z0-9_.\u00ab\u00bb']+)",
                line,
            )
            if m:
                kind, name = m.group(1), m.group(2)
                qname = ".".join(ns + [name]) if ns else name
                out[qname] = (kind, rel)
            i += 1
    return out


def split_binders_and_type(sig: str) -> tuple[str, str]:
    """Split a Lean axiom signature `<binders> : <ret>` at the top-level `:`."""
    depth = 0
    i = 0
    n = len(sig)
    while i < n:
        c = sig[i]
        if c in "({[":
            depth += 1
        elif c in ")}]":
            depth -= 1
        elif c == ":" and depth == 0:
            return sig[:i].strip(), sig[i + 1 :].strip()
        i += 1
    raise SystemExit(f"Could not find top-level ':' in signature: {sig!r}")


def emit_lean_signature_check(
    out_path: pathlib.Path,
    type_decls: list[tuple[str, str]],
    fun_decls: list[tuple[str, str]],
    fun_monos: list[str],
) -> None:
    lines: list[str] = [
        "-- Auto-generated by scripts/check_external_templates.py.",
        "-- Typechecks EVERY raw Aeneas template type and function signature against its",
        "-- linked definition/axiom in `Kernel.TypesExternal` and `Kernel.FunsExternal`.",
        "import Kernel.TypesExternal",
        "import Kernel.FunsExternal",
        "open Aeneas Aeneas.Std Result ControlFlow Error",
        "open Kernel",
        "set_option linter.unusedVariables false",
        "set_option maxHeartbeats 1000000",
        "",
        "namespace TemplateSignatureCheck",
        "",
    ]
    for idx, (name, sig) in enumerate(type_decls):
        binders, ret = split_binders_and_type(sig)
        ty_expr = f"∀ {binders}, {ret}" if binders else ret
        lines.append(f"noncomputable def check_type_{idx} : {ty_expr} := @{name}")
    lines.append("")
    for idx, (name, sig) in enumerate(fun_decls):
        binders, ret = split_binders_and_type(sig)
        ty_expr = f"∀ {binders}, {ret}" if binders else ret
        lines.append(f"noncomputable def check_fun_{idx} : {ty_expr} := @{name}")
    lines.append("")
    for idx, name in enumerate(fun_monos):
        lines.append(
            f"noncomputable def check_mono_{idx} := @{name}.closure_mono"
        )
    lines.append("")
    lines.append("end TemplateSignatureCheck")
    out_path.write_text("\n".join(lines) + "\n")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--emit-lean-check",
        type=pathlib.Path,
        default=None,
        help="Emit a Lean file typechecking every template signature against its linked decl.",
    )
    args = ap.parse_args()

    type_decls, _ = parse_template_decls(GEN / "TypesExternal_Template.lean")
    fun_decls, fun_monos = parse_template_decls(GEN / "FunsExternal_Template.lean")
    type_tmpl = [n for n, _ in type_decls]
    fun_tmpl = [n for n, _ in fun_decls]

    type_impl = parse_defined_names(
        [
            MODELS / "BigUintTypes.lean",
            MODELS / "StdTypes.lean",
            MODELS / "CollectionsTypes.lean",
            GEN / "TypesExternal.lean",
        ]
    )
    fun_impl = parse_defined_names(
        [
            MODELS / "FxHash.lean",
            MODELS / "BigUint.lean",
            MODELS / "Std.lean",
            MODELS / "Collections.lean",
            MODELS / "HashExternal.lean",
            MODELS / "StdExtra.lean",
            GEN / "FunsExternal.lean",
        ]
    )

    missing_types = [t for t in type_tmpl if t not in type_impl]
    missing_funs = [f for f in fun_tmpl if f not in fun_impl]

    def_types = [t for t in type_tmpl if t in type_impl and type_impl[t][0] != "axiom"]
    ax_types = [t for t in type_tmpl if t in type_impl and type_impl[t][0] == "axiom"]

    def_funs = [f for f in fun_tmpl if f in fun_impl and fun_impl[f][0] != "axiom"]
    ax_funs = [f for f in fun_tmpl if f in fun_impl and fun_impl[f][0] == "axiom"]

    print(
        f"Types template: {len(type_tmpl)} total | {len(def_types)} defined | "
        f"{len(ax_types)} opaque axioms | {len(missing_types)} missing"
    )
    print(
        f"Funs  template: {len(fun_tmpl)} total (+ {len(fun_monos)} closure_mono) | "
        f"{len(def_funs)} defined | {len(ax_funs)} remaining axioms | {len(missing_funs)} missing"
    )
    if missing_types:
        print("MISSING TYPES:", missing_types, file=sys.stderr)
    if missing_funs:
        print("MISSING FUNS:", missing_funs, file=sys.stderr)

    if args.emit_lean_check is not None:
        emit_lean_signature_check(args.emit_lean_check, type_decls, fun_decls, fun_monos)
        print(f"Wrote Lean signature check: {args.emit_lean_check}")

    print("\n--- Digests ---")
    for p in sorted(
        [
            GEN / "Types.lean",
            GEN / "Funs.lean",
            GEN / "Monotonicity.lean",
            GEN / "TypesExternal_Template.lean",
            GEN / "FunsExternal_Template.lean",
            GEN / "TypesExternal.lean",
            GEN / "FunsExternal.lean",
            GEN / "Generated.stamp",
        ]
        + list(MODELS.glob("*.lean"))
    ):
        print(f"  {sha256(p)[:16]}  {p.relative_to(ROOT)}")

    return 1 if (missing_types or missing_funs) else 0


if __name__ == "__main__":
    raise SystemExit(main())
