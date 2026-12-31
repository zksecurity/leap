#!/usr/bin/env python3
"""release/verifier-licenses.py CHECKOUT: verifier-licenses.md, the licenses of what may be linked into leap-claim-verifier on the machines
that leap is released for, printed. Its rows are those that licenses.py writes into a release, with where each text is from and what a release may
not have yet."""
from __future__ import annotations

import sys
from pathlib import Path
from typing import Any

import licenses

HEAD = """# Licenses of the claim verifier's crates

These {n} Rust crates are the normal dependencies of `leap-claim-verifier`, direct or not, that Cargo takes on x86-64 or aarch64. All that is linked into it is among them, and so are procedural macros and crates that nothing uses. A release has their texts in `third-party/crates/`, which [`licenses.py`](licenses.py) collects. `verifier-licenses.py` writes this file, to be written again when `leap/claim-verifier/Cargo.lock` changes.

A text is from the crate's package, from the root of the repository that has the crate, or from [`crate-licenses/`](crate-licenses) when the package leaves it out.
"""
OPEN = """
## Open cases

A release is not built while one of these {n} is open. [`crate-licenses/`](crate-licenses) says what their repositories have.

{cases}
"""


def place(package: dict[str, Any]) -> str:
    """Where the license text of PACKAGE is from."""
    root, files = licenses.its_texts(package)
    if not files:
        return "**none**"
    if root == Path(package["manifest_path"]).parent:
        return "package"
    return f"[`{root.name}`](crate-licenses/{root.name})" if root.parent == licenses.LEFT_OUT else "repository"


def page(packages: list[dict[str, Any]]) -> str:
    cases = [f"- {case}." for p in packages if (case := licenses.open_case(p))]
    rows = [f"| {p['name']} | {p['version']} | {p['license'] or '**none**'} | {place(p)} | {licenses.origin(p)} |" for p in packages]
    return "\n".join([HEAD.format(n=len(packages)) + (OPEN.format(n=len(cases), cases="\n".join(cases)) if cases else ""),
                      "## All crates\n", "| Crate | Version | License | Text | Source |", "|---|---|---|---|---|", *rows, ""])


def main(argv: list[str]) -> int:
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    checkout = Path(argv[0]).resolve()
    of = [licenses.graph(checkout, checkout / "leap/claim-verifier/Cargo.toml", f"{arch}-unknown-linux-gnu") for arch in ("x86_64", "aarch64")]
    try:
        print(page(licenses.merged(of)), end="")
    except licenses.Refused as e:
        print(f"release/verifier-licenses.py: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
