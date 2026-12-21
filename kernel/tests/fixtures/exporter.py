"""Export declaration closures with the lean4export writer shipped in stock Lean."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

PIN = Path(__file__).resolve().parents[3] / "leap/lean-meta/lean-toolchain"
# TEMPORARY STAGING: export with Lean 4.38 (`v4.38.0-rc2`) when installed, rewriting only the
# line-1 format header from 3.2.0 to 3.1.0 until the standalone Reader branch switches `parse.rs`
# to `3.2.<digits>` and `leap/lean-meta/lean-toolchain` moves to 4.38.
TOOLCHAIN_438 = "leanprover/lean4:v4.38.0-rc2"
TOOLCHAIN = PIN.read_text().strip()
LEGACY_PIN = Path(__file__).resolve().parents[2] / "verification/refinement/lean-toolchain"
LEGACY_TOOLCHAIN = LEGACY_PIN.read_text().strip()


def _resolve_toolchain(toolchain: str) -> str:
    if toolchain != TOOLCHAIN:
        return toolchain
    try:
        out = subprocess.check_output(["elan", "toolchain", "list"], text=True)
        if TOOLCHAIN_438 in out:
            return TOOLCHAIN_438
    except OSError:
        pass
    return toolchain


def _bridge_format_310(data: bytes) -> bytes:
    """TEMPORARY STAGING: rewrite native 3.2.0 line-1 format header to 3.1.0 until Reader switches
    `parse.rs` metadata to `3.2.<digits>`. Remove when Reader merges."""
    first, sep, rest = data.partition(b"\n")
    if b'"3.2.' in first:
        obj = json.loads(first.decode("utf-8"))
        fmt = obj.get("meta", {}).get("format")
        if isinstance(fmt, dict) and str(fmt.get("version", "")).startswith("3.2."):
            fmt["version"] = "3.1.0"
            return json.dumps(obj, separators=(",", ":")).encode("utf-8") + sep + rest
    return data


def _level_positive(levels: dict[int, dict], lid: int) -> bool:
    if lid == 0:
        return False
    rec = levels.get(lid, {})
    if "succ" in rec:
        return True
    if "max" in rec:
        a, b = rec["max"]
        return _level_positive(levels, a) or _level_positive(levels, b)
    if "imax" in rec:
        _, b = rec["imax"]
        return _level_positive(levels, b)
    return False


def _upgrade_inductives_438(data: bytes) -> bytes:
    """TEMPORARY STAGING: upgrade legacy 4.36/4.37 inductive records (which carry `isReflexive`
    instead of the five Lean 4.38 flags) to the 4.38 JSON schema. No-op when records already
    carry `isImpredicative`. Remove once fixture exports move to native Lean 4.38 / 3.2.0."""
    lines = data.decode("utf-8").splitlines()
    levels: dict[int, dict] = {0: {"zero": True}}
    exprs: dict[int, dict] = {}
    out: list[str] = []
    for line in lines:
        obj = json.loads(line)
        if "il" in obj:
            levels[obj["il"]] = obj
            out.append(line)
        elif "ie" in obj:
            exprs[obj["ie"]] = obj
            out.append(line)
        elif "inductive" in obj:
            ind = obj["inductive"]
            types = ind["types"]
            if types and "isImpredicative" in types[0]:
                out.append(line)
                continue
            ctors = ind["ctors"]
            recs = ind.get("recs", [])
            ctor_by_name = {c["name"]: c for c in ctors}
            t0 = types[0]
            # Find result sort level of first type former.
            cur = t0["type"]
            while "forallE" in exprs.get(cur, {}):
                cur = exprs[cur]["forallE"]["body"]
            res_lvl = exprs.get(cur, {}).get("sort", 0)
            is_prop = res_lvl == 0
            never_zero = _level_positive(levels, res_lvl)
            block_rec = any(t.get("isRec", False) for t in types)
            legacy_large = (
                bool(recs) and len(recs[0]["levelParams"]) > len(t0["levelParams"])
            )
            if is_prop:
                if len(types) == 1 and len(t0["ctors"]) == 0:
                    is_impredicative = False
                    is_k = False
                    has_large_elim = True
                elif (
                    len(types) == 1
                    and len(t0["ctors"]) == 1
                    and ctor_by_name[t0["ctors"][0]]["numFields"] == 0
                ):
                    is_impredicative = False
                    is_k = True
                    has_large_elim = True
                elif (
                    len(types) == 1
                    and len(t0["ctors"]) == 1
                    and t0["numIndices"] == 0
                    and not block_rec
                    and legacy_large
                ):
                    is_impredicative = False
                    is_k = False
                    has_large_elim = True
                else:
                    is_impredicative = True
                    is_k = False
                    has_large_elim = False
            else:
                is_impredicative = False
                is_k = False
                can_eta0 = (
                    len(t0["ctors"]) == 1
                    and t0["numIndices"] == 0
                    and not block_rec
                )
                has_large_elim = (
                    never_zero
                    or (len(types) == 1 and (len(t0["ctors"]) == 0 or can_eta0))
                )
            new_types = []
            for t in types:
                t2 = {k: v for k, v in t.items() if k != "isReflexive"}
                can_proj = (
                    not is_impredicative
                    and len(t["ctors"]) == 1
                    and t["numIndices"] == 0
                )
                has_eta = can_proj and not block_rec
                t2["isImpredicative"] = is_impredicative
                t2["isK"] = is_k
                t2["hasProjections"] = can_proj
                t2["hasEta"] = has_eta
                t2["hasLargeElim"] = has_large_elim
                new_types.append(t2)
            if not has_large_elim:
                if legacy_large:
                    # Legacy 4.37 recursor had an extra elim universe (e.g. Acc); omit supplied rec.
                    new_recs = []
                else:
                    new_recs = [{**r, "rules": []} for r in recs]
            else:
                new_recs = recs
            out.append(
                json.dumps(
                    {"inductive": {**ind, "types": new_types, "recs": new_recs}},
                    separators=(",", ":"),
                )
            )
        else:
            out.append(line)
    return ("\n".join(out) + "\n").encode("utf-8")


def invoke(tool, args, cwd, *, toolchain=TOOLCHAIN, env=None):
    tc = _resolve_toolchain(toolchain)
    return subprocess.check_output(
        ["elan", "run", tc, tool, *args], cwd=cwd,
        env={**os.environ, **(env or {}), "LEAN_PATH": str(cwd), "LEAN_SRC_PATH": ""},
    )


def run_lean(source: Path, args: list[str], cwd: Path) -> bytes:
    return invoke("lean", ["--run", source.resolve(), *args], cwd.resolve())


def export(source: Path | str, names: list[str], *, unsafe: bool = False, toolchain: str = TOOLCHAIN, env=None) -> bytes:
    """Compile a local source or load a toolchain module. Empty roots select the whole module."""
    with tempfile.TemporaryDirectory() as work:
        if isinstance(source, Path):
            module = source.stem
            (Path(work) / source.name).write_bytes(source.read_bytes())
            invoke("lean", ["-o", module + ".olean", source.name], work, toolchain=toolchain, env=env)
        else:
            module = source
        args = ["--export-unsafe"] if unsafe else []
        args.append(module)
        if names:
            args.extend(["--", *names])
        raw = invoke("leanexport", args, work, toolchain=toolchain, env=env)
        return _upgrade_inductives_438(_bridge_format_310(raw))
