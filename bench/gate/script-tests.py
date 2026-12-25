#!/usr/bin/env python3
"""bench/gate/script-tests.py: the unit tests of the repository's scripts, every test_*.py that git tracks, each file in a
process of its own in its directory, as many at once as the machine has cores. Prints each file's time, and a failing
one's output. Exits 1 when a file failed or has no test."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import time


def run(path: Path) -> tuple[Path, float, bool, str]:
    begun = time.monotonic()
    done = subprocess.run([sys.executable, "-B", "-m", "unittest", path.stem], cwd=path.parent,
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
    return path, time.monotonic() - begun, done.returncode == 0, done.stdout


def main() -> int:
    top = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).rstrip("\n"))
    files = subprocess.check_output(["git", "-C", str(top), "ls-files", "-z", "--", ":(glob)**/test_*.py"], text=True).split("\0")[:-1]
    failed = []
    with ThreadPoolExecutor(os.cpu_count() or 1) as pool:
        for path, seconds, passed, output in pool.map(run, [top / f for f in files]):
            name = path.relative_to(top)
            print(f"{'ok' if passed else 'FAILED'} {name} {seconds:.1f} s", flush=True)
            if not passed:
                failed.append(str(name))
                print(output, flush=True)
    print(f"script-tests: {len(files) - len(failed)} of {len(files)} files passed" + "".join(f"\n  failed: {f}" for f in failed))
    return int(bool(failed) or not files)


if __name__ == "__main__":
    sys.exit(main())
