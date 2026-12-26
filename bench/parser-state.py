#!/usr/bin/env python3
"""Report the parser tables in a build's dependency snapshot (.lake/leap/build/deps/snap)."""
import argparse
import json
import os
from pathlib import Path
import struct

# leap/src/parse/flat_parsers.rs. Versions 3 through 6 share this prefix of Header
# and the layouts of SEC_PS_MODULES_TABLE (FlatModSlot) and SEC_PS_DEPS_TABLE (FlatStr).
HEADER = struct.Struct('<8s12I')
SECTION = struct.Struct('<QQ')


def state(path):
    with path.open('rb') as src:
        size = os.fstat(src.fileno()).st_size
        prefix = src.read(HEADER.size + 17 * SECTION.size)
        if len(prefix) != HEADER.size + 17 * SECTION.size:
            raise ValueError(f'{path} has a truncated header')
        magic, version, *_, modules_mask, deps_mask = HEADER.unpack_from(prefix)
        if magic != b'LEAPPRS1' or version not in (3, 4, 5, 6):
            raise ValueError(f'{path} has unknown parser format {magic!r} version {version}')

        header_bytes = HEADER.size + (28 if version <= 4 else 30) * SECTION.size
        if size < header_bytes:
            raise ValueError(f'{path} has a truncated header')

        def count(section, slot, mask):
            offset, length = SECTION.unpack_from(prefix, HEADER.size + section * SECTION.size)
            slots, remainder = divmod(length, slot.size)
            if (offset + length > size or remainder or slots & (slots - 1)
                    or mask != max(0, slots - 1) or (slots and offset < header_bytes)):
                raise ValueError(f'{path} has an invalid parser table in section {section}')
            src.seek(offset)
            return sum(first != 0xffffffff for first, in slot.iter_unpack(src.read(length)))

        return dict(file=path.name, modules=count(16, struct.Struct('<I4x'), deps_mask),
                    compiled=count(14, struct.Struct('<I12x'), modules_mask), bytes=size)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('snapshot', type=Path)
    snap = parser.parse_args().snapshot
    if not snap.is_dir():
        parser.error(f'{snap} is not a snapshot directory')
    print(json.dumps([state(f) for f in sorted(snap.glob('parsers-base-*.bin'))]))


if __name__ == '__main__':
    main()
