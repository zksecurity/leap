#!/usr/bin/env python3
"""verifier-keys.py VERIFIER KERNEL: whether the program VERIFIER (leap-claim-verifier, as a release packages it) checks claims
with the verifying keys that the kernel sources KERNEL pin. The pin is the SHA-256 of the keys in the kernel's build.rs, which
is part of what its artifacts are of, so that a kernel never takes what another one's verifier accepted."""
import re
import subprocess
import sys
from pathlib import Path

PIN = re.compile(r'b"vlean:[^"]*:vk\d+:([0-9a-f]{64})"')


def pinned(kernel: Path) -> str:
    pins = PIN.findall((kernel / "build.rs").read_text())
    if len(pins) != 1:
        raise SystemExit(f"verifier-keys.py: {kernel}/build.rs pins {len(pins)} sets of verifying keys, not one")
    return pins[0]


def held(verifier: Path) -> str:
    keys = subprocess.run([verifier, "--keys"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, text=True, check=True).stdout.strip()
    if not re.fullmatch(r"[0-9a-f]{64}", keys):
        raise SystemExit(f"verifier-keys.py: {verifier} does not say which keys it has: {keys[:100]!r}")
    return keys


def main(verifier: str, kernel: str) -> None:
    has, wants = held(Path(verifier).absolute()), pinned(Path(kernel))
    if has != wants:
        raise SystemExit(f"verifier-keys.py: {verifier} has the verifying keys {has}, and the kernel pins {wants}")
    print(f"verifying keys {has}")


if __name__ == "__main__":
    main(*sys.argv[1:])
