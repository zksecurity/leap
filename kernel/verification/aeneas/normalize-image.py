#!/usr/bin/env python3
"""Factor generated evaluator monotonicity into separately checked small proofs.

The public function bodies and their partial-fixpoint equations are unchanged.
Generic per-body lemmas avoid repeating the full mutual tuple's order search;
the mutual proofs supply Lean's actual tuple order explicitly.

Updated for origin/main (178-definition nbe mutual block):
- Keeps `maxHeartbeats 1000000` on the evaluator `mutual` block (200000 times
  out on the 24-binder `eval_app_loop1_loop0` monotonicity proof even though
  all 178 `nbe.evaluatorMono{i}` lemmas pass at 20000).
- Optional `--fix-codegen` applies the 4 post-processing fixes needed when
  running an unpatched prebuilt `aeneas@6ada8662` binary (equivalent to
  `patches/04..07` against `zksecurity/aeneas-pp@6ada8662`).
- Optional `--keep-templates` retains `*_Template.lean` (useful for slice runs).
"""
from pathlib import Path
import argparse
import re

parser = argparse.ArgumentParser()
parser.add_argument('root', type=Path)
parser.add_argument('--fix-codegen', action='store_true',
                    help='Patch the 4 known aeneas@6ada8662 codegen edges in generated Lean files')
parser.add_argument('--keep-templates', action='store_true',
                    help='Keep TypesExternal_Template.lean and FunsExternal_Template.lean')
args = parser.parse_args()
root = args.root

for filename in ('Types.lean', 'Funs.lean'):
    path = root / filename
    capped = re.sub(r'(set_option maxHeartbeats )([0-9]+)',
                    lambda match: match[1] + str(min(int(match[2]), 200000)),
                    path.read_text())
    path.write_text(capped)

source = (root / 'Funs.lean').read_text()
position = re.search(r'^def nbe\.Engine\.eval\s', source, re.M).start()
start = source.rindex('set_option maxHeartbeats', 0, source.rindex('mutual\n', 0, position))
a = source.index('mutual\n', start) + len('mutual\n')
b = source.index('\nend\n', a)
chunks = source[a:b].strip().split('\npartial_fixpoint')
assert not chunks.pop().strip()


def top_separator(text, token, offset=0):
    depth = 0
    for i in range(offset, len(text)):
        char = text[i]
        if char in '({[':
            depth += 1
        elif char in ')}]':
            depth -= 1
        elif depth == 0 and text.startswith(token, i):
            return i
    raise ValueError(token)


def binder_names(binders):
    result = []
    depth = 0
    begin = 0
    for i, char in enumerate(binders):
        if char in '({[':
            if depth == 0:
                begin = i + 1
            depth += 1
        elif char in ')}]':
            depth -= 1
            if depth == 0:
                result.extend(binders[begin:i].split(':', 1)[0].split())
    return result


functions = []
for chunk in chunks:
    match = re.search(r'^def\s+([^\s(:]+)', chunk, re.M)
    assert match
    signature = chunk[match.end():]
    colon = top_separator(signature, ':')
    equal = top_separator(signature, ':=', colon + 1)
    binders = signature[:colon].strip()
    result = signature[colon + 1:equal].strip()
    body = signature[equal + 2:].strip()
    functions.append((match[1], chunk[:match.start()], binders, result, body))

name_index = {name: i for i, (name, *_) in enumerate(functions)}
tokens = re.compile(r'"(?:\\.|[^"\\])*"|[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*')
parts = []
types = ['(∀ ' + binders + ', ' + result + ')' for _, _, binders, result, _ in functions]
orders = []
for _, _, binders, _, _ in functions:
    order = '(inferInstance)'
    for argument in reversed(binder_names(binders)):
        order = '(@Lean.Order.instOrderPi _ _ (fun ' + argument + ' => ' + order + '))'
    orders.append(order)

for i, (name, doc, binders, result, body) in enumerate(functions):
    used = sorted({name_index[t[0]] for t in tokens.finditer(body) if t[0] in name_index})

    def replace(match):
        index = name_index.get(match[0])
        return match[0] if index is None else f'(call{index} recursion)'

    rewritten = tokens.sub(replace, body)
    parameters = '\n'.join(
        f'    (call{j} : recursionDomain → {types[j]})\n'
        f'    (mono{j} : @Lean.Order.monotone recursionDomain inferInstance {types[j]} {orders[j]} call{j})'
        for j in used
    )
    parts.append(
        f'set_option maxHeartbeats 20000 in\n'
        f'theorem nbe.evaluatorMono{i} {{recursionDomain : Type}} [Lean.Order.PartialOrder recursionDomain]\n'
        f'{parameters} :\n'
        f'    @Lean.Order.monotone recursionDomain inferInstance {types[i]} {orders[i]}\n'
        f'      (fun recursion {binders} =>\n'
        f'      {rewritten}) := by\n'
        f'  kernel_monotonicity\n'
    )

parts.append('set_option maxHeartbeats 1000000 in\nmutual\n')
for i, (name, doc, binders, result, body) in enumerate(functions):
    parts.append(
        f'{doc.strip()}\n'
        f'def {name}\n'
        f'  {binders} :\n'
        f'  {result} :=\n'
        f'  {body}\n'
        f'partial_fixpoint monotonicity by\n'
        f'  kernel_monotonicity_using nbe.evaluatorMono{i}\n'
    )
parts.append('end\n')

header = source[:start].replace(
    'public import Kernel.Types',
    'public import Kernel.Types\npublic import Kernel.Monotonicity',
)
(root / 'Funs.lean').write_text(header + '\n'.join(parts) + source[b + len('\nend\n'):])

if args.fix_codegen:
    types_path = root / 'Types.lean'
    t = types_path.read_text()
    t = t.replace(
        '(parentClauses := ["markerCopyInst", "markerCopyInst"])',
        '(parentClauses := ["markerCopyInst", "markerCopyInst1"])',
    )
    t = t.replace(
        '  markerCopyInst : core.marker.Copy Self\n  markerCopyInst : core.marker.Copy Self_NonZeroInner',
        '  markerCopyInst : core.marker.Copy Self\n  markerCopyInst1 : core.marker.Copy Self_NonZeroInner',
    )
    # Keep Rust's `mk` field name. Lean accepts it when the structure names its constructor.
    t = t.replace('structure native.Fix where\n', 'structure native.Fix where\n  make ::\n')
    types_path.write_text(t)

    funs_path = root / 'Funs.lean'
    f = funs_path.read_text()
    f = f.replace(
        '  markerCopyInst := core.marker.CopyUsize\n  markerCopyInst := core.num.niche_types.NonZeroUsizeInner.Insts.CoreMarkerCopy',
        '  markerCopyInst := core.marker.CopyUsize\n  markerCopyInst1 := core.num.niche_types.NonZeroUsizeInner.Insts.CoreMarkerCopy',
    )
    f = f.replace('(core.ops.deref.DerefVec ', '(@core.ops.deref.DerefVec ')
    f = f.replace(
        '  next_back :=\n    alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back\n}',
        '  next_back :=\n    @alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back T A\n}',
    )
    funs_path.write_text(f)

    for ext_name in ('FunsExternal.lean', 'FunsExternal_Template.lean'):
        ext_path = root / ext_name
        if ext_path.exists():
            e = ext_path.read_text()
            e = e.replace(
                '(Dyn (fun _dyn => core.any.Any _dyn))',
                '(Dyn.{0, 0} (fun (_dyn : Type 0) => core.any.Any.{0} _dyn))',
            )
            ext_path.write_text(e)

for filename in ('Types.lean', 'Funs.lean'):
    path = root / filename
    path.write_text(re.sub(r'[ \t]+$', '', path.read_text(), flags=re.M))

if not args.keep_templates:
    for filename in ('FunsExternal_Template.lean', 'TypesExternal_Template.lean'):
        (root / filename).unlink(missing_ok=True)

print(f'Factored monotonicity for {len(functions)} evaluator definitions')
