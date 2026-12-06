#!/usr/bin/env python3
"""Regression run over inputs whose intended verdict is known independently of this checker.

- `arena/`: the Arena's small tests, with the outcome from their YAML files.
- `conleche/`: con-leche's `tests/e2e` fixtures (github.com/leanprover/con-leche at e3fd221), with
  con-leche's own expectations from `tests/e2e-expected.txt`. Where con-leche gives no
  verdict (it declines, times out or crashes) we must decline or run out of time or memory too.
  A fixture in `tests/conleche/` stands in for con-leche's of the same name: the same input exported
  by Lean 4.35, whose Nat definitions the checker's native arithmetic recognizes.
- `catalog/`: langbench-eval's soundness-bug witnesses. Safe False proofs must be rejected; `catalog-acceptances.tsv` identifies accepted inputs whose False claims are unsafe or partial.
- `official-findings/`: inputs the official kernel wrongly accepts, which must be rejected.
- `unsafe-inductive/`: reduced unsafe inductive blocks exported from Lean.
- `mutual-definitions/`: reduced partial and unsafe mutual definition blocks exported from Lean.
- `malformed-input/`: syntactically valid exports with invalid records.
- `reserved/`: declarations of the names with builtin meanings: `prelude.ndjson`, Init's canonical
  ones, must be accepted; the others declare a reserved name with the wrong kind or as unsafe or
  partial, and must be rejected.
- `slices/`: valid proofs by computation from verification projects (`tests/slices/`, made by
  `tests/slice.py`), which must be accepted within the timeout.

A rejected input that declares unsafe or partial constants may be declined instead: this
checker does not vouch for unsafe code, and declining does not accept it.

`tests/deviations.tsv` lists the fixtures where we deliberately give a different outcome
than con-leche, each with its reason.

Each case runs in its own systemd scope capped at REGRESS_MEMORY. Source roots come from the environment (CONLECHE, CATALOG_WITNESSES, OFFICIAL_FINDINGS,
ARENA); the defaults are this machine's paths. A missing or empty fixture folder, or an Arena test
without its outcome file, is an error. Prints every mismatch and exits 1 if there is any.
"""
import concurrent.futures
import gzip
import os
from pathlib import Path
import subprocess
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
HOME = Path.home()
BINARY = Path(os.environ.get("CHECKER", ROOT / "target/release/leap-kernel"))
ARENA = Path(os.environ.get("ARENA", HOME / "code/leap-scratch/kernel-data/arena"))
CONLECHE = Path(os.environ.get("CONLECHE", "/tmp/lka-src/con-leche"))
CATALOG = Path(os.environ.get("CATALOG_WITNESSES", HOME / "code/langbench-eval/soundness-bugs/witnesses"))
FINDINGS = Path(os.environ.get("OFFICIAL_FINDINGS", HOME / "code/leap-scratch/kernel-data/official-kernel-findings"))
TIMEOUT = int(os.environ.get("REGRESS_TIMEOUT", "30"))
MEMORY = os.environ.get("REGRESS_MEMORY", "8G")

# Running out of time or memory gives no verdict, as a decline does.
ACCEPT, REJECT, DECLINE, NO_VERDICT = {"0"}, {"1"}, {"2"}, {"2", "timeout", "out-of-memory"}
# con-leche's exit codes: 0 accept, 1 reject, 2 decline, 3 malformed input, 124 timeout, 134 crash.
CONLECHE_OUTCOMES = {"0": ACCEPT, "1": REJECT, "2": NO_VERDICT, "3": REJECT, "124": NO_VERDICT, "134": NO_VERDICT}
DEVIATION_OUTCOMES = {"accept": ACCEPT, "reject": REJECT, "decline": DECLINE}


def fixtures(paths, root):
    """`paths` (the fixtures found under `root`) as a sorted list; exits if there are none."""
    paths = sorted(paths)
    if not paths:
        sys.exit(f"no fixtures in {root}")
    return paths


def arena_cases():
    exports = ARENA / "_build/tests"
    for folder in ["tutorial", "bugs", "other", "corner-cases", "perf"]:
        for path in fixtures((exports / folder).rglob("*.ndjson"), exports / folder):
            expected, timeout = REJECT if "bad" in path.parts else ACCEPT, TIMEOUT
            config = ARENA / "tests" / path.relative_to(exports).with_suffix(".yaml")
            if path.parent.name not in ("good", "bad"):
                config = yaml.safe_load(config.read_text())
                expected = {"accept": ACCEPT, "reject": REJECT, "either": ACCEPT | REJECT}[config["outcome"]]
                timeout = max(timeout, config.get("timeout", 0))
            yield expected, f"arena/{path.relative_to(exports)}", path, timeout


def conleche_cases():
    ours = {path.name for path in (ROOT / "tests/conleche").glob("*.ndjson")}
    deviations = {}
    for line in (ROOT / "tests/deviations.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            name, outcome, _reason = line.split("\t")
            deviations[name] = DEVIATION_OUTCOMES[outcome]
    for line in (CONLECHE / "tests/e2e-expected.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            code, name = line.split()
            path = ROOT / "tests/conleche" / name
            if not path.exists():
                path = CONLECHE / "tests/e2e" / name
            if not path.exists():
                path = path.with_name(name + ".gz")
            ours.discard(name)
            yield deviations.pop(name, CONLECHE_OUTCOMES[code]), f"conleche/{name}", path, TIMEOUT
    if deviations:
        sys.exit(f"deviations for fixtures con-leche does not list: {sorted(deviations)}")
    if ours:
        sys.exit(f"fixtures in tests/conleche/ con-leche does not list: {sorted(ours)}")


def rejected_cases():
    accepted = {}
    for line in (ROOT / "tests/catalog-acceptances.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            name, reason = line.split("\t")
            accepted[name] = reason
    unsafe = [b'"isUnsafe":true', b'"safety":"unsafe"', b'"safety":"partial"']
    for prefix, root in [("catalog", CATALOG), ("official-findings", FINDINGS)]:
        for path in fixtures(root.rglob("*.ndjson"), root):
            data = path.read_bytes()
            expected = REJECT | DECLINE if any(u in data for u in unsafe) else REJECT
            name = f"{prefix}/{path.relative_to(root)}"
            if name in accepted:
                accepted.pop(name)
                expected = ACCEPT
            yield expected, name, path, TIMEOUT
    if accepted:
        sys.exit(f"acceptance expectations for missing catalog fixtures: {sorted(accepted)}")


def slice_cases():
    for path in fixtures((ROOT / "tests/slices").glob("*.ndjson.gz"), ROOT / "tests/slices"):
        yield ACCEPT, f"slices/{path.name}", path, TIMEOUT


def unsafe_inductive_cases():
    for path in fixtures((ROOT / "tests/unsafe-inductive").glob("*.ndjson"), ROOT / "tests/unsafe-inductive"):
        yield ACCEPT, f"unsafe-inductive/{path.name}", path, TIMEOUT


def mutual_definition_cases():
    for path in fixtures((ROOT / "tests/mutual-definitions").glob("*.ndjson"), ROOT / "tests/mutual-definitions"):
        yield ACCEPT, f"mutual-definitions/{path.name}", path, TIMEOUT


def malformed_cases():
    for path in fixtures((ROOT / "tests/malformed-input").glob("*.ndjson"), ROOT / "tests/malformed-input"):
        yield REJECT, f"malformed-input/{path.name}", path, TIMEOUT


def reserved_cases():
    for path in sorted((ROOT / "tests/reserved").glob("*.ndjson")):
        yield ACCEPT if path.name == "prelude.ndjson" else REJECT, f"reserved/{path.name}", path, TIMEOUT


def check(path, timeout, threads):
    """Check the input at `path` with `threads` checking threads: the outcome (an exit code,
    "timeout" or "out-of-memory") and what the checker wrote to standard error."""
    data = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    try:
        process = subprocess.run(
            ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={MEMORY}", "-p", "MemorySwapMax=0", str(BINARY)],
            input=data, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            timeout=timeout, env={**os.environ, "KERNEL_THREADS": str(threads)},
        )
        actual, detail = str(process.returncode), process.stderr.decode(errors="replace").strip()
        if process.returncode in (-9, 137):
            actual = "out-of-memory"
    except subprocess.TimeoutExpired:
        actual, detail = "timeout", ""
    return actual, detail


def cases():
    return [
        *arena_cases(), *conleche_cases(), *rejected_cases(),
        *slice_cases(), *unsafe_inductive_cases(), *mutual_definition_cases(), *malformed_cases(), *reserved_cases(),
    ]


def run(case):
    expected, name, path, timeout = case
    actual, detail = check(path, timeout, 2)
    return actual in expected, "/".join(sorted(expected)), actual, name, detail.splitlines()[-1][:200] if detail else ""


def main():
    selected = [c for c in cases() if len(sys.argv) == 1 or any(f in c[1] for f in sys.argv[1:])]
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("REGRESS_JOBS", "4"))) as pool:
        results = list(pool.map(run, selected))
    failures = [r for r in results if not r[0]]
    for _, expected, actual, name, detail in failures:
        print(f"FAIL {name}: expected {expected}, got {actual}  {detail}")
    print(f"{len(results) - len(failures)}/{len(results)} as expected")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
