#!/usr/bin/env python3
"""stock_key.py WORKSPACE TARGETS: the key of stock's heartbeat rows for a project (stock-rows.sh's inputs): the
workspace's commit (relative to the shared data), its manifest and toolchain, the targets file, its options (options.py)
and the stock side's scripts. A row set made for a key stays valid until one of these changes."""
import hashlib
import subprocess
import sys
from pathlib import Path

S = Path.home() / 'code/leap-scratch'
here = Path(__file__).resolve().parent


def key(ws, targets):
    w = S / ws
    head = subprocess.run(['git', '-C', str(w), 'rev-parse', 'HEAD'], capture_output=True, text=True,
                          check=True).stdout.strip()
    options = subprocess.run([sys.executable, '-B', str(here / 'options.py'), str(w)], capture_output=True, text=True,
                             check=True).stdout
    h = hashlib.sha256()
    for part in (head, (w / 'lake-manifest.json').read_bytes(), (w / 'lean-toolchain').read_bytes(),
                 Path(targets).read_bytes(), options, (here / 'stock-heartbeats.lean').read_bytes(),
                 (here / 'stock-rows.sh').read_bytes(), (here / 'options.py').read_bytes()):
        h.update(part if isinstance(part, bytes) else part.encode())
        h.update(b'\0')
    return h.hexdigest()[:16]


if __name__ == '__main__':
    print(key(sys.argv[1], sys.argv[2]))
