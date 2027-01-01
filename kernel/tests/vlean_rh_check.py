#!/usr/bin/env python3
"""Run the full Riemann hypothesis statement-hash, pin, certified-admission, and duplicate-replay
check against a Lean 4.36 NDJSON export file.

Usage:
    kernel/tests/vlean_rh_check.py /path/to/challenge.ndjson

Exits non-zero when the argument is missing or the file does not exist.
"""
import os
from pathlib import Path
import subprocess
import sys


def main() -> int:
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <rh-challenge.ndjson>", file=sys.stderr)
        return 2
    path = Path(sys.argv[1]).resolve()
    if not path.is_file():
        print(f"vlean_rh_check: export file not found: {path}", file=sys.stderr)
        return 1
    kernel_dir = Path(__file__).resolve().parents[1]
    env = {**os.environ, "VLEAN_RH_NDJSON": str(path)}
    cmd = [
        "cargo",
        "test",
        "--release",
        "--locked",
        "--lib",
        "vlean::tests::rh_challenge_export_from_env",
        "--",
        "--ignored",
        "--exact",
        "--nocapture",
    ]
    return subprocess.call(cmd, cwd=kernel_dir, env=env)


if __name__ == "__main__":
    raise SystemExit(main())
