#!/usr/bin/env python3
"""options.py WORKSPACE: the workspace's Lean options as stock-heartbeats.lean takes them, one OPTION=VALUE a line: its
lakefile's `leanOptions` (lakefile.toml's [leanOptions] table, or every `leanOptions := #[⟨`name, value⟩, …]` of
lakefile.lean, its package's and its libraries') and the `-DOPTION=VALUE` entries of its `moreLeanArgs`. A `weak.` option is the option without the prefix (Lake applies it when
the option is registered, and setting an unregistered one changes nothing)."""
import re
import sys
import tomllib
from pathlib import Path

ws = Path(sys.argv[1])
options = []
toml, lean = ws / 'lakefile.toml', ws / 'lakefile.lean'
if toml.is_file():
    data = tomllib.loads(toml.read_text())

    def flatten(prefix, table):
        for k, v in table.items():
            if isinstance(v, dict):
                yield from flatten(f'{prefix}{k}.', v)
            else:
                yield f'{prefix}{k}', v
    options += list(flatten('', data.get('leanOptions', {})))
    options += [tuple(a[2:].split('=', 1)) for a in data.get('moreLeanArgs', []) if a.startswith('-D')]
elif lean.is_file():
    text = re.sub(r'--[^\n]*', '', lean.read_text())
    for m in re.finditer(r'leanOptions\s*:=\s*#\[(.*?)\]', text, re.S):
        options += re.findall(r'⟨\s*`([\w.]+)\s*,\s*([^⟩]+?)\s*⟩', m.group(1))
    for m in re.finditer(r'moreLeanArgs\s*:=\s*#\[(.*?)\]', text, re.S):
        options += [tuple(a[2:].split('=', 1)) for a in re.findall(r'"(-D[^"]+)"', m.group(1))]
for name, value in options:
    value = str(value).lower() if isinstance(value, bool) else str(value).strip('"')
    print(f'{name.removeprefix("weak.")}={value}')
