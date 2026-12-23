"""Extract the crate identities in Rust's mangled symbols from a fresh verbose Cargo build."""
import re
import sys
from pathlib import Path

log, flag = sys.argv[1:]
crates = {}
for line in Path(log).read_text().splitlines():
    match = re.search(r'--crate-name (leap_elab|leap_kernel|lean_rt) .*?--crate-type (lib|bin) .*? -C metadata=([0-9a-f]+)', line)
    if match:
        name, kind, value = match.groups()
        key = f'{name}.{kind}'
        if flag not in line.rstrip('`').split():
            sys.exit(f'Expected PGO flag missing for {key}')
        if key in crates:
            sys.exit(f'Duplicate crate in PGO build: {key}')
        crates[key] = value
if set(crates) != {'leap_elab.bin', 'leap_elab.lib', 'leap_kernel.lib', 'lean_rt.lib'}:
    sys.exit(f'Incomplete PGO crate identities in {sys.argv[1]}: {sorted(crates)}')
for key in sorted(crates):
    print(key, crates[key])
