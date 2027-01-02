#!/usr/bin/env python3
"""From a warm project with stock imports, run

    python3 /path/to/check-script.py STOCK_LAKE LEAP_LAKE python3 scripts/transfer_inventory.py
    python3 /path/to/check-script.py STOCK_LAKE LEAP_LAKE lake env lean -DmaxHeartbeats=20000 FILE

Both lake paths must be absolute. Intercept the script's lake env lean invocations while
temporary sources and their input files still exist. Compare synchronous command counts
at the original limit. Emit TSV to stderr and keep Leap's stdout for the script. Requires
a fresh elaboration of each target and exclusive use of the workspace build directory.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def compare(module, stock, leap):
    expected = {}
    for line in stock.splitlines():
        if line.startswith('{"k":'):
            row = json.loads(line)
            if row["k"] != len(expected):
                raise ValueError("nonconsecutive stock profile")
            expected[row["k"]] = row
    if not expected:
        raise ValueError("empty stock profile")
    seen = set()
    failed = False
    for line in leap.splitlines():
        name, k, pos, count, end, policy = line.split("\t")
        if name != module:
            continue
        key = int(k)
        row = expected.get(key)
        if int(count) < 0 or key in seen or not row or row["line"] != int(pos) or policy != "sync":
            raise ValueError(f"unmatched command: {line}")
        seen.add(key)
        delta = int(count) - row["heartbeats"]
        verdict = "error" if row["end"] != "ok" or end != "ok" else "over" if delta > 0 else "ok"
        print(module, k, pos, row["kind"], row["heartbeats"], count, delta, verdict, sep="\t", file=sys.stderr)
        failed |= verdict != "ok"
    if seen != expected.keys():
        raise ValueError(f"{module}: missing Leap commands {sorted(expected.keys() - seen)}")
    return failed


def profile(args):
    if len(args) != 4 or args[:3] != ["env", "lean", "-DmaxHeartbeats=20000"]:
        raise SystemExit(f"unexpected lake invocation: {args}")
    file = Path(args[3]).absolute()
    module = file.stem
    root = Path(sys.argv[0]).parent
    stock, leap = json.loads((root / "paths").read_text())
    path = os.environ["PATH"].split(os.pathsep, 1)[1]
    def env(lake):
        return dict(os.environ, PATH=str(Path(lake).parent) + os.pathsep + path)
    rows = subprocess.check_output(
        [stock, "env", "lean", "--run", HERE / "stock-heartbeats.lean", file, module, "maxHeartbeats=20000"],
        env=env(stock), text=True)
    build = Path(".lake/leap/build")
    old = build.stat() if build.exists() else None
    status = subprocess.call([leap, *args[:3], "-DElab.async=false", file],
                             env=dict(env(leap), LEAP_PROFILE_BUILD="1"))
    if old and os.path.samestat(old, build.stat()):
        raise SystemExit("no fresh build directory")
    actual = subprocess.check_output([sys.executable, HERE / "leap-rows.py", ".lake/leap/build.log"], text=True)
    failed = compare(module, rows, actual)
    with (root / "checks").open("a") as out:
        print("failed" if failed or status else "ok", file=out)
    return status


def main():
    if Path(sys.argv[0]).name == "lake":
        return profile(sys.argv[1:])
    stock, leap, *command = sys.argv[1:]
    if not command or not all(Path(p).is_absolute() for p in (stock, leap)):
        raise SystemExit(__doc__)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "lake").symlink_to(Path(__file__).resolve())
        (root / "paths").write_text(json.dumps([stock, leap]))
        status = subprocess.call(command, env=dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"]))
        if status:
            return status
        if not (root / "checks").exists():
            raise SystemExit("no lake env lean calls observed")
        return int("failed" in (root / "checks").read_text().splitlines())


if __name__ == "__main__":
    sys.exit(main())
