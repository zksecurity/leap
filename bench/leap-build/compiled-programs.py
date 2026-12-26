#!/usr/bin/env python3
"""Repeatable check for native Lean executables against stock Lake.

Builds and runs executables from Lean's `tests/compile`, `tests/compile_bench`, and
`lean-bench` (`kind = "lake-exe"`), verifying that each runnable program builds into a
native executable (no `LEAPEXE1` launcher trailer) and matches stock Lean's exit status
and output.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path
from typing import Any

LAUNCHER_MAGIC = b"LEAPEXE1"
WARN_RE = re.compile(r"warning:.*using the launcher because (.+)")


def is_launcher(exe: Path) -> bool:
    if not exe.is_file():
        return False
    size = exe.stat().st_size
    if size < len(LAUNCHER_MAGIC):
        return False
    with exe.open("rb") as f:
        f.seek(size - len(LAUNCHER_MAGIC))
        return f.read(len(LAUNCHER_MAGIC)) == LAUNCHER_MAGIC


def normalize_output(text: str) -> str:
    """Normalize wall-clock measurement lines printed by compile_bench programs."""
    out = []
    for line in text.splitlines():
        if line.startswith("measurement: "):
            parts = line.split()
            out.append(" ".join(parts[:2]))
        else:
            out.append(line)
    return "\n".join(out) + ("\n" if text.endswith("\n") else "")


def extract_fallback_reason(log: str) -> str | None:
    m = WARN_RE.search(log)
    return m.group(1).strip() if m else None


def row_passed(row: dict[str, Any], require_native: bool = True) -> bool:
    if row.get("skipped"):
        return True
    if row.get("stock_build_rc") != 0 or row.get("leap_build_rc") != 0:
        return False
    if not row.get("stock_exists") or not row.get("leap_exists"):
        return False
    if require_native and not row.get("leap_native"):
        return False
    return bool(row.get("exit_match")) and bool(row.get("output_match"))


def run_cmd(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
    timeout: int = 300,
) -> tuple[int, str, str, float]:
    t0 = time.monotonic()
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            errors="replace",
            timeout=timeout,
        )
        return p.returncode, p.stdout, p.stderr, time.monotonic() - t0
    except subprocess.TimeoutExpired as e:
        out = e.stdout if isinstance(e.stdout, str) else ""
        return 124, out, f"TIMEOUT after {timeout}s", time.monotonic() - t0


def base_env(home: Path, elan_home: Path, extra: dict[str, str] | None = None) -> dict[str, str]:
    env = {
        "HOME": str(home),
        "ELAN_HOME": str(elan_home),
        "PATH": f"{elan_home / 'bin'}:/usr/local/bin:/usr/bin:/bin",
        "LC_ALL": "C.UTF-8",
        "LAKE_NO_CACHE": "1",
        "LAKE_ARTIFACT_CACHE": "false",
    }
    if extra:
        env.update(extra)
    return env


def parse_init_sh(init_sh: Path, bench_mode: bool = False) -> dict[str, Any]:
    """Source a Lean test `.init.sh` in bash and extract TEST_ARGS, TEST_EXIT, and env vars."""
    if not init_sh.is_file():
        return {"args": [], "exit": "0", "env": {}, "lean_args": [], "leanc_args": []}
    script = f"""
set_stack_size_to_maximum() {{ :; }}
TEST_ARGS=()
TEST_LEAN_ARGS=()
TEST_LEANC_ARGS=()
TEST_EXIT=0
TEST_BENCH={'1' if bench_mode else ''}
source {json.dumps(str(init_sh))}
export _TEST_EXIT="$TEST_EXIT"
python3 -c '
import json, os, sys
sep1 = sys.argv.index("--SEP1--")
sep2 = sys.argv.index("--SEP2--")
args = sys.argv[1:sep1]
lean_args = sys.argv[sep1+1:sep2]
leanc_args = sys.argv[sep2+1:]
env_keys = ["LEAN_STACK_SIZE_KB", "LEAN_ABORT_ON_NONLINEAR", "LEAN_BACKTRACE"]
print(json.dumps({{
    "args": args,
    "lean_args": lean_args,
    "leanc_args": leanc_args,
    "exit": os.environ.get("_TEST_EXIT", "0"),
    "env": {{k: os.environ[k] for k in env_keys if k in os.environ}},
}}))
' "${{TEST_ARGS[@]}}" "--SEP1--" "${{TEST_LEAN_ARGS[@]}}" "--SEP2--" "${{TEST_LEANC_ARGS[@]}}"
"""
    p = subprocess.run(["bash", "-c", script], capture_output=True, text=True)
    if p.returncode != 0:
        return {"args": [], "exit": "0", "env": {}, "lean_args": [], "leanc_args": [], "parse_err": p.stderr.strip()}
    return json.loads(p.stdout.strip())


def eval_lake_exe(
    name: str,
    src_dir: Path,
    exe_name: str,
    args: list[str],
    run_env: dict[str, str],
    expected_exit: str,
    stock_lake: Path,
    leap_bin: Path,
    stock_home: Path,
    leap_home: Path,
    elan_home: Path,
    work_root: Path,
    toolchain: str,
    timeout: int = 300,
    rounds: int = 1,
) -> dict[str, Any]:
    res: dict[str, Any] = {"name": name, "exe": exe_name}
    stock_dir = work_root / f"{name}.stock"
    leap_dir = work_root / f"{name}.leap"
    shutil.copytree(src_dir, stock_dir, symlinks=True)
    shutil.copytree(src_dir, leap_dir, symlinks=True)
    for d in (stock_dir, leap_dir):
        (d / "lean-toolchain").write_text(toolchain + "\n")

    s_env = base_env(stock_home, elan_home)
    l_env = base_env(leap_home, elan_home)

    sc, so, se, st = run_cmd([str(stock_lake), "build", exe_name], stock_dir, s_env, timeout=timeout)
    res["stock_build_rc"] = sc
    res["stock_build_s"] = round(st, 3)
    if sc != 0:
        res["stock_build_err"] = (se or so).strip()[-500:]

    lc, lo, le, lt = run_cmd([str(leap_bin), "build", exe_name], leap_dir, l_env, timeout=timeout)
    res["leap_build_rc"] = lc
    res["leap_build_s"] = round(lt, 3)
    leap_log = (lo + "\n" + le).strip()
    if lc != 0:
        res["leap_build_err"] = leap_log[-500:]
    fallback = extract_fallback_reason(leap_log)
    if fallback:
        res["fallback_reason"] = fallback

    stock_exe = stock_dir / ".lake/build/bin" / exe_name
    leap_exe = leap_dir / ".lake/build/bin" / exe_name
    res["stock_exists"] = stock_exe.is_file()
    res["leap_exists"] = leap_exe.is_file()
    res["leap_native"] = leap_exe.is_file() and not is_launcher(leap_exe)

    if sc != 0 or lc != 0 or not stock_exe.is_file() or not leap_exe.is_file():
        shutil.rmtree(stock_dir, ignore_errors=True)
        shutil.rmtree(leap_dir, ignore_errors=True)
        return res

    s_run_env = base_env(stock_home, elan_home, run_env)
    l_run_env = base_env(leap_home, elan_home, run_env)
    s_times, l_times = [], []
    s_rc = l_rc = 0
    s_out = l_out = l_err = ""
    for r in range(rounds):
        order = ("stock", "leap") if r % 2 == 0 else ("leap", "stock")
        for arm in order:
            if arm == "stock":
                s_rc, s_out, _, dt = run_cmd([str(stock_exe), *args], stock_dir, s_run_env, timeout=timeout)
                s_times.append(dt)
            else:
                l_rc, l_out, l_err, dt = run_cmd([str(leap_exe), *args], leap_dir, l_run_env, timeout=timeout)
                l_times.append(dt)

    res["stock_run_rc"] = s_rc
    res["leap_run_rc"] = l_rc
    res["stock_run_s"] = round(statistics.median(s_times), 4)
    res["leap_run_s"] = round(statistics.median(l_times), 4)
    exit_ok = (l_rc == s_rc) if expected_exit != "nonzero" else (l_rc != 0 and s_rc != 0)
    out_ok = normalize_output(l_out) == normalize_output(s_out)
    res["exit_match"] = exit_ok
    res["output_match"] = out_ok
    if not out_ok:
        res["stock_out_head"] = s_out[:200]
        res["leap_out_head"] = l_out[:200]
        res["leap_err_head"] = l_err[:200]

    shutil.rmtree(stock_dir, ignore_errors=True)
    shutil.rmtree(leap_dir, ignore_errors=True)
    return res


def run_lean_bench_suite(
    args: argparse.Namespace,
    work_root: Path,
    filt: re.Pattern[str] | None,
) -> list[dict[str, Any]]:
    bench_root = Path(args.lean_bench) / "benchmarks"
    results = []
    for d in sorted(bench_root.iterdir()):
        toml_path = d / "bench.toml"
        if not toml_path.is_file():
            continue
        cfg = tomllib.loads(toml_path.read_text())
        if cfg.get("kind") != "lake-exe":
            continue
        if filt and not filt.search(d.name):
            continue
        print(f"[lean-bench] {d.name} ...", flush=True)
        r = eval_lake_exe(
            name=d.name,
            src_dir=d,
            exe_name=cfg["exe"],
            args=[str(a) for a in cfg.get("args", [])],
            run_env={k: str(v) for k, v in cfg.get("env", {}).items()},
            expected_exit="0",
            stock_lake=Path(args.stock_lake),
            leap_bin=Path(args.leap),
            stock_home=Path(args.stock_home),
            leap_home=Path(args.leap_home),
            elan_home=Path(args.elan_home),
            work_root=work_root,
            toolchain=args.toolchain,
            timeout=args.timeout,
            rounds=args.rounds,
        )
        r["suite"] = "lean-bench"
        print(
            f"  -> build(s={r['stock_build_rc']},l={r['leap_build_rc']}) "
            f"native={r['leap_native']} match={r.get('output_match')} "
            f"fallback={r.get('fallback_reason', '-')}",
            flush=True,
        )
        results.append(r)
    return results


def run_lean_compile_dir(
    suite_name: str,
    src_dir: Path,
    args: argparse.Namespace,
    work_root: Path,
    filt: re.Pattern[str] | None,
) -> list[dict[str, Any]]:
    results = []
    for lean_file in sorted(src_dir.glob("*.lean")):
        stem = lean_file.stem
        if filt and not filt.search(lean_file.name):
            continue
        if (src_dir / f"{lean_file.name}.no_compile").exists() or (src_dir / f"{lean_file.name}.no_compile_test").exists():
            results.append({"suite": suite_name, "name": lean_file.name, "skipped": "no_compile"})
            continue
        if (src_dir / f"{lean_file.name}.no_test").exists():
            results.append({"suite": suite_name, "name": lean_file.name, "skipped": "no_test"})
            continue
        if (src_dir / f"{lean_file.name}.before.sh").exists():
            results.append({"suite": suite_name, "name": lean_file.name, "skipped": "has_before_sh"})
            continue
        meta = parse_init_sh(src_dir / f"{lean_file.name}.init.sh")
        proj = work_root / f"stage_{suite_name}_{stem}"
        if proj.exists():
            shutil.rmtree(proj)
        proj.mkdir(parents=True)
        shutil.copy2(lean_file, proj / "Main.lean")
        for companion in src_dir.glob(f"{lean_file.name}.*"):
            if companion.name.endswith((".init.sh", ".out.expected", ".do_interpret", ".no_interpret", ".no_interpret_test")):
                continue
            if companion.is_file():
                shutil.copy2(companion, proj / companion.name)
        resolved_args = []
        for a in meta["args"]:
            cand = src_dir / a
            if cand.exists() and not (proj / a).exists():
                resolved_args.append(str(cand.resolve()))
            else:
                resolved_args.append(a)
        lakefile = 'name = "prog"\ndefaultTargets = ["prog"]\n\n[[lean_exe]]\nname = "prog"\nroot = "Main"\n'
        (proj / "lakefile.toml").write_text(lakefile)
        print(f"[{suite_name}] {lean_file.name} ...", flush=True)
        r = eval_lake_exe(
            name=f"{suite_name}_{stem}",
            src_dir=proj,
            exe_name="prog",
            args=resolved_args,
            run_env=meta["env"],
            expected_exit=meta["exit"],
            stock_lake=Path(args.stock_lake),
            leap_bin=Path(args.leap),
            stock_home=Path(args.stock_home),
            leap_home=Path(args.leap_home),
            elan_home=Path(args.elan_home),
            work_root=work_root,
            toolchain=args.toolchain,
            timeout=args.timeout,
            rounds=args.rounds,
        )
        r["suite"] = suite_name
        r["source_file"] = lean_file.name
        shutil.rmtree(proj, ignore_errors=True)
        print(
            f"  -> build(s={r['stock_build_rc']},l={r['leap_build_rc']}) "
            f"native={r['leap_native']} match={r.get('output_match')} exit={r.get('exit_match')} "
            f"fallback={r.get('fallback_reason', '-')}",
            flush=True,
        )
        results.append(r)
    return results


def default_toolchain() -> str:
    tc = Path(__file__).resolve().parents[2] / "leap/lean-meta/lean-toolchain"
    return tc.read_text().strip() if tc.is_file() else "leanprover/lean4:v4.37.0"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--suite", choices=["lean-bench", "compile-bench", "compile", "all"], default="all")
    ap.add_argument("--leap", required=True, help="Path to leap binary")
    ap.add_argument("--stock-lake", required=True, help="Path to stock lake binary")
    ap.add_argument("--leap-home", required=True, help="HOME for leap (with compiler kit installed or reachable)")
    ap.add_argument("--stock-home", required=True, help="HOME for stock lake")
    ap.add_argument("--elan-home", default=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    ap.add_argument("--toolchain", default=default_toolchain())
    ap.add_argument("--lean-bench", help="Path to lean-bench checkout (required for lean-bench/all)")
    ap.add_argument("--lean4-src", help="Path to lean4 source checkout (required for compile/compile-bench/all)")
    ap.add_argument("--filter", default="", help="Regular expression matching program names")
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--rounds", type=int, default=1)
    ap.add_argument("--allow-launcher", action="store_true", help="Do not fail when a program falls back to the launcher")
    ap.add_argument("--out", help="Optional JSON output path")
    args = ap.parse_args()

    suites = ["lean-bench", "compile-bench", "compile"] if args.suite == "all" else [args.suite]
    if "lean-bench" in suites and not args.lean_bench:
        ap.error("--lean-bench is required for suite lean-bench/all")
    if ("compile" in suites or "compile-bench" in suites) and not args.lean4_src:
        ap.error("--lean4-src is required for suite compile/compile-bench/all")

    filt = re.compile(args.filter) if args.filter else None
    work_root = Path(tempfile.mkdtemp(prefix="leap-compiled-programs-"))
    rows: list[dict[str, Any]] = []
    try:
        for suite in suites:
            if suite == "lean-bench":
                rows.extend(run_lean_bench_suite(args, work_root, filt))
            elif suite == "compile-bench":
                rows.extend(run_lean_compile_dir("compile_bench", Path(args.lean4_src) / "tests/compile_bench", args, work_root, filt))
            else:
                rows.extend(run_lean_compile_dir("compile", Path(args.lean4_src) / "tests/compile", args, work_root, filt))
    finally:
        shutil.rmtree(work_root, ignore_errors=True)

    if args.out:
        Path(args.out).write_text(json.dumps(rows, indent=2) + "\n")

    require_native = not args.allow_launcher
    runnable = [r for r in rows if not r.get("skipped")]
    skipped = len(rows) - len(runnable)
    native = sum(1 for r in runnable if r.get("leap_native"))
    matched = sum(1 for r in runnable if r.get("exit_match") and r.get("output_match"))
    failed = [r for r in runnable if not row_passed(r, require_native=require_native)]
    print(
        f"compiled-programs: {native}/{len(runnable)} native, {matched}/{len(runnable)} matched, "
        f"{skipped} skipped, {len(failed)} failed"
    )
    for r in failed:
        print(
            f"  FAIL {r['name']}: build=({r.get('stock_build_rc')},{r.get('leap_build_rc')}) "
            f"native={r.get('leap_native')} match={r.get('output_match')} exit={r.get('exit_match')} "
            f"reason={r.get('fallback_reason', '-')}"
        )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
