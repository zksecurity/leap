"""Read the two module tables used by bench/parser-state.py."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

READER = Path(__file__).with_name('parser-state.py')


class ParserState(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.snap = Path(tmp.name)

    def read(self):
        return subprocess.run([sys.executable, '-B', READER, self.snap], capture_output=True, text=True)

    def test_counts_occupied_slots_in_each_base(self):
        expected = []
        (self.snap / 'parser-plan-key.bin').touch()
        for version in range(3, 7):
            size = 56 + 16 * (28 if version < 5 else 30)
            data = bytearray(size)
            struct.pack_into('<8sI', data, 0, b'LEAPPRS1', version)
            struct.pack_into('<I', data, 52, 1)
            struct.pack_into('<QQ', data, 56 + 16 * 16, size, 16)
            data += struct.pack('<IIII', 0xffffffff, 0, 0, 3)
            if version != 3:
                struct.pack_into('<I', data, 48, 1)
                struct.pack_into('<QQ', data, 56 + 14 * 16, len(data), 32)
                data += struct.pack('<I12xI12x', 0, 0xffffffff)
            path = self.snap / f'parsers-base-{version}.bin'
            path.write_bytes(data)
            expected.append(dict(file=path.name, modules=1, compiled=int(version != 3), bytes=len(data)))
        result = self.read()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), expected)

    def test_unknown_and_truncated_bases_are_errors(self):
        path = self.snap / 'parsers-base-bad.bin'
        for data in [b'', struct.pack('<8sI', b'LEAPPRS1', 99) + bytes(524)]:
            path.write_bytes(data)
            result = self.read()
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, '')


if __name__ == '__main__':
    unittest.main()
