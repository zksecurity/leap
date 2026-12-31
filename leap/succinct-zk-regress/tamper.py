"""tamper.py VERIFIER CLAIM: what leap-claim-verifier says of a zero-knowledge claim with several proofs, and of the same file changed
in every way that must not pass. The last proof in CLAIM assumes two theorems of two claims, which both need the first one, and has one
statement."""
import base64, json, struct, subprocess, sys
verifier, text = sys.argv[1], open(sys.argv[2]).read()
lines = text.splitlines(keepends=True)
header, nodes = lines[0], []
for line in lines[1:]:
    if line.startswith('{"k":"node"'): nodes.append([])
    nodes[-1].append(line)
*earlier, last = nodes

def says(text):
    answer = json.loads(subprocess.run([verifier], input=text.encode(), stdout=subprocess.PIPE, check=True).stdout)
    return [o['name'] for o in answer['openings']] if 'openings' in answer else answer['refused']['reason']
join = lambda nodes: header + ''.join(line for node in nodes for line in node)
def edit(node, kind, change, which=0):
    """`node` with `change` made to the record of this kind, written as vlean writes it."""
    at = [i for i, line in enumerate(node) if json.loads(line)['k'] == kind][which]
    record = json.loads(node[at]); change(record)
    return node[:at] + [json.dumps(record, separators=(',', ':'), ensure_ascii=False) + '\n'] + node[at + 1:]
def set_to(**fields): return lambda record: record.update(fields)
def flip(record, at=5000):
    data = bytearray(base64.b64decode(record['data'])); data[at] ^= 1
    record['data'] = base64.b64encode(data).decode()
records = [json.loads(line) for line in last]
assumed = [r for r in records if r['k'] == 'assumption']; stated = [r for r in records if r['k'] == 'statement']
assert len(assumed) >= 2 and len(stated) == 1 and len(earlier) >= 2
all_axioms = stated[0]['axioms']; assert len(all_axioms) == 3
cited = next(k for k, node in enumerate(earlier) if any(json.loads(l).get('address') == assumed[0]['address'] for l in node if '"statement"' in l))
other = next(k for k in range(len(earlier)) if k != cited)

assert says(text) == [stated[0]['name']], says(text)
assert says(join(earlier + [last])) == [stated[0]['name']]
# An assumption that nothing proves, a proof that is needed later than it comes, or not at all, or that is there twice.
for what, changed in {
    'without a claim it builds on': join(earlier[:cited] + earlier[cited + 1:] + [last]), 'the last proof alone': join([last]),
    'the last proof first': join([last] + earlier), 'a proof twice': join([earlier[0]] + earlier + [last]),
    'a proof that nothing needs': join(earlier + [last, earlier[0]]), 'another bound assumed': join(earlier + [edit(last, 'assumption', set_to(axioms=[]))]),
    'another theorem assumed': join(earlier + [edit(last, 'assumption', set_to(info=stated[0]['info']))]),
    'assumptions in another order': join(earlier + [[last[0], last[2], last[1], *last[3:]]]),
    # What a line says, in another spelling, and what vlean does not write.
    'a space': text.replace('"k":"node",', '"k": "node",', 1), 'no last LF': text[:-1], 'CR': text.replace('\n', '\r\n', 1), 'a word more': text + 'x\n',
    'a field twice': text.replace('"release":0', '"release":0,"release":0', 1), 'half of it': text[:len(text) // 2], 'no proof': join(earlier + [last[:-1]]),
    # A statement that is no longer what its hashes are of.
    'another name': join(earlier + [edit(last, 'statement', lambda r: r.update(name=r['name'] + 'x'))]),
    'another hash': join(earlier + [edit(last, 'statement', set_to(info=assumed[0]['info']))]),
    'an axiom that is not one of the three': join(earlier + [edit(last, 'statement', set_to(axioms=[assumed[0]['address']]))]),
}.items(): assert says(changed) == 'damaged', (what, says(changed))
# Files that fit together, with a proof of something else.
for what, changed in {
    'a changed proof': join(earlier + [edit(last, 'proof', flip)]), 'a changed proof that it builds on': join(earlier[:other] + [edit(earlier[other], 'proof', flip)] + earlier[other + 1:] + [last]),
    'an assumption left out': join(earlier[:cited] + earlier[cited + 1:] + [[last[0], *last[2:]]]), 'fewer axioms': join(earlier + [edit(last, 'statement', set_to(axioms=[]))]),
    'the proof of another claim': join(earlier + [last[:-1] + [earlier[other][-1]]]), 'a proof with more at its end': join(earlier + [edit(last, 'proof', lambda r: r.update(data=base64.b64encode(base64.b64decode(r['data']) + b'\0').decode()))]),
    'no proof in it': join(earlier + [edit(last, 'proof', set_to(data=''))]), 'another codec': join(earlier + [edit(last, 'proof', set_to(codec='openvm-stark-v1'))]),
}.items(): assert says(changed) == 'unproven', (what, says(changed))
for what, changed, wants in [
    ('another release', join(earlier + [edit(last, 'node', set_to(release=7))]), 'otherVersion'), ('another hash version', text.replace('"hash_version":6', '"hash_version":7', 1), 'otherVersion'),
    ('another format', text.replace('"version":3', '"version":4', 1), 'otherFormat'), ('called the older format', text.replace('"version":3', '"version":2', 1), 'damaged')]:
    assert says(changed) == wants, (what, says(changed))
print('what it takes from others, and what it refuses: as expected')

# leap-kernel's questions: for the statement of the last proof alone, with the axioms that the claim permits.
server = subprocess.Popen([verifier, '--serve-socket'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
digest = lambda h: b''.join(struct.pack('<I', int(h[i:i + 8], 16)) for i in range(0, 64, 8))
def ask(of, allowed):
    claim = text.encode()
    server.stdin.write(b'VLV1' + struct.pack('<QIB', 1, 1, allowed) + digest(of['address']) + digest(of['info']) + struct.pack('<I', len(claim)) + claim); server.stdin.flush()
    head = server.stdout.read(18); server.stdout.read(struct.unpack('<I', head[14:])[0])
    return head[12], head[13]
assert ask(stated[0], 7) == (0, 0)
for allowed in range(7): assert ask(stated[0], allowed) == (1, 7), allowed
assert ask(assumed[0], 7) == (1, 7), 'a theorem that the claim only builds on'
server.stdin.close(); assert server.wait() == 0
print("leap-kernel's questions: as expected")
