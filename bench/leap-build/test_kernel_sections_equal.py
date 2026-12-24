"""kernel-sections-equal.py on small artifacts written here, in the layouts kernel/src/artifact and leap/src/artifact.rs have."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name('kernel-sections-equal.py')
SELF = 0xffffffff
u32 = lambda *n: struct.pack(f'<{len(n)}I', *n)
blob = lambda b: u32(len(b)) + b


def section(module, decls, imports=(), order=None, blocks=None):
    """MODULE's kernel section: `decls` are (name, unsafe, what it names, fingerprint or None), installed in the order
    `order`. A definition's body is the constant it names, 'x' or 'Module.x' with that module's `imports` entry
    (hash, its names in order); with a fingerprint it is a theorem, which has no body. `blocks` are the sizes of the blocks,
    each of one declaration by default."""
    decls = [decls[i] for i in order or range(len(decls))]
    own = [d[0] for d in decls]
    names = b'\0' + b''.join(b'\1' + u32(SELF, 0) + blob(n.encode()) for n in own)
    terms = [b'\1' + u32(SELF, 0)]
    payload = b''
    for name, unsafe, target, fingerprint in decls:
        payload += bytes([unsafe, 0]) + u32(0) + u32(SELF, 0)
        if fingerprint is not None:
            payload += b'\2\2' + fingerprint * 16
            continue
        module_of, _, short = target.rpartition('.')
        slot = [m for m, _, _ in imports].index(module_of) if module_of else SELF
        row = imports[slot][2].index(short) if module_of else own.index(short)
        terms.append(b'\2' + u32(slot, row) + u32(0))
        payload += b'\1' + u32(SELF, len(terms) - 1) + b'\0\0'
    refs = u32(len(imports)) + b''.join(blob(m.encode()) + h * 32 for m, h, _ in imports)
    blocks = blocks or [1] * len(decls)
    directory, at = u32(len(blocks)), 0
    for size in blocks:
        directory += bytes([2 if decls[at][1] else 0]) + u32(size) + bytes([at]) * 32
        directory += b''.join(u32(SELF, i + 1) + b'\0' + u32(0) for i in range(at, at + size))
        at += size
    return (b'leap-kernel-section' + u32(2) + b't' * 32 + b'\0' + blob(module.encode()) + refs + refs
            + u32(len(own) + 1) + names + u32(1) + b'\0' + directory + u32(len(terms)) + b''.join(terms) + payload)


def artifact(kernel, constants=b'proofs', digest=b'h'):
    head, parts = 16 + 2 * 56, [(1, constants), (5, kernel)]
    directory, at = b'', head
    for kind, data in parts:
        directory += struct.pack('<IIQQ', kind, 2, at, len(data)) + digest * 32
        at += len(data)
    return b'leapartifact' + u32(head) + directory + constants + kernel


class KernelSectionsEqual(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def compare(self, a, b):
        for side, modules in (('a', a), ('b', b)):
            d = self.root / side
            d.mkdir(exist_ok=True)
            for f in d.iterdir(): f.unlink()
            for name, data in modules.items(): (d / name).write_bytes(data)
        run = subprocess.run([sys.executable, '-B', SCRIPT, self.root / 'a', self.root / 'b'], capture_output=True, text=True)
        return run.returncode, run.stdout + run.stderr

    BASE = [('f', 0, 'f', None), ('u', 1, 'f', None), ('g', 0, 'f', None), ('t', 0, '', b'1')]

    def build(self, order, h, body='g', fingerprint=b'1', constants=b'proofs', unsafe=1):
        """`Base` in `order`, and `Use` over it, naming a constant of `Base` by its position there."""
        base = [d if d[0] != 't' else ('t', 0, '', fingerprint) for d in self.BASE]
        base = [d if d[0] != 'u' else ('u', unsafe, 'f', None) for d in base]
        names = [base[i][0] for i in order]
        return {'Base': artifact(section('Base', base, order=order), constants, h),
                'Use': artifact(section('Use', [('use', 0, 'Base.' + body, None)], [('Base', h, names)]))}

    def test_identical(self):
        self.assertEqual(self.compare(self.build([0, 1, 2, 3], b'x'), self.build([0, 1, 2, 3], b'x'))[0], 0)

    def test_another_order_and_what_follows_from_it(self):
        code, out = self.compare(self.build([0, 1, 2, 3], b'x'), self.build([0, 2, 3, 1], b'y', fingerprint=b'2'))
        self.assertEqual(code, 0, out)
        self.assertIn('own declarations in another order', out)

    def test_real_differences(self):
        plain = self.build([0, 1, 2, 3], b'x')
        for label, other in (('body', self.build([0, 1, 2, 3], b'x', body='u')), ('safety', self.build([0, 1, 2, 3], b'x', unsafe=0)),
                             ('proof', self.build([0, 1, 2, 3], b'y', fingerprint=b'2', constants=b'others')),
                             ('missing', plain | {'Base': artifact(section('Base', self.BASE[:3]), digest=b'x')})):
            with self.subTest(label):
                code, out = self.compare(plain, other)
                self.assertEqual(code, 1, out)
                self.assertIn('DIFFERS', out)

    def test_a_proof_that_names_what_moved_into_the_same_place(self):
        """`t` is proved by `Base`'s row 0, `f` before the swap and `g` after it, so its fingerprint stays."""
        def build(order, h, proof):
            use = section('Use', [('t', 0, '', b'1')], [('Base', h, [])])
            return {'Base': artifact(section('Base', self.BASE[:3], order=order), digest=h), 'Use': artifact(use, proof)}
        code, out = self.compare(build([0, 1, 2], b'x', b'by f'), build([2, 1, 0], b'y', b'by g'))
        self.assertEqual(code, 1, out)
        self.assertIn('Use DIFFERS', out)
        code, out = self.compare(build([0, 1, 2], b'x', b'by f'), build([2, 1, 0], b'y', b'by f'))
        self.assertEqual(code, 0, out)

    def test_a_section_over_another_version_of_its_import(self):
        a, b = self.build([0, 1, 2, 3], b'x'), self.build([0, 2, 3, 1], b'y')
        code, out = self.compare(a, b | {'Use': a['Use']})
        self.assertEqual(code, 1, out)
        self.assertIn('names another version of its imports', out)

    def test_another_block(self):
        decls = [('u', 1, 'u', None), ('v', 1, 'v', None)]
        one, two = ({'M': artifact(section('M', decls, blocks=blocks))} for blocks in ([2], [1, 1]))
        code, out = self.compare(one, two)
        self.assertEqual(code, 0, out)
        self.assertIn('same meaning, in other blocks', out)

    def test_a_row_of_an_import_where_only_own_rows_are(self):
        """Each table a section writes whole: the kernel would read such a row in the import's table, which may have another
        name, level or term there."""
        whole = self.build([0, 1, 2, 3], b'x')
        kernel = whole['Use'][128 + len(b'proofs'):]
        name, level = kernel.index(blob(b'use')) - 8, kernel.index(b'\1' + u32(SELF, 0) + b'\2') + 1
        declared = kernel.index(bytes([0] * 32) + u32(SELF, 1)) + 32
        body, ty = kernel.rindex(b'\1' + u32(SELF, 1)) + 1, kernel.rindex(u32(SELF, 0))
        for label, at in (('name', name), ('level', level), ('declaration', declared), ('body', body), ('type', ty)):
            with self.subTest(label):
                self.assertEqual(kernel[at:at + 4], u32(SELF))
                other = whole | {'Use': artifact(kernel[:at] + u32(0) + kernel[at + 4:], digest=b'h')}
                for a, b in ((whole, other), (other, whole)):
                    code, out = self.compare(a, b)
                    self.assertEqual(code, 1, out)
                    self.assertIn('of import 0', out)

    def test_an_artifact_that_was_cut_off(self):
        whole = self.build([0, 1, 2, 3], b'x')
        for length in (13, 134, len(whole['Use']) - 1):
            short = whole | {'Use': whole['Use'][:length]}
            code, out = self.compare(short, short)
            self.assertEqual(code, 1, out)
            self.assertIn('cut off', out)

    def test_a_module_only_one_side_has(self):
        whole, other = self.build([0, 1, 2, 3], b'x'), self.build([0, 2, 3, 1], b'y')
        code, out = self.compare({'Use': whole['Use']}, other)
        self.assertEqual(code, 1, out)
        self.assertIn('another version of an import that was not compared', out)
        code, out = self.compare(whole, {'Base': whole['Base']})
        self.assertEqual(code, 0, out)
        self.assertIn("not compared: ['Use']", out)


if __name__ == '__main__':
    unittest.main()
