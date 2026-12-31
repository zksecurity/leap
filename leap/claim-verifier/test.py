"""test.py VERIFIER CLAIM: leap-kernel's questions about a claim with one opening, right and wrong ones."""
import json, os, struct, subprocess, sys
verifier, claim = sys.argv[1], open(sys.argv[2], 'rb').read()
shown = json.loads(subprocess.run([verifier], input=claim, stdout=subprocess.PIPE, check=True).stdout)['openings'][0]
opening = next(record for record in map(json.loads, claim.splitlines()) if record['k'] == 'opening')
assert shown['name'] == opening['name']
mask = sum(1 << i for i, a in enumerate(['propext', 'Classical.choice', 'Quot.sound']) if a in shown['axioms'])
# A parent can leave more open than the streams it means to give.
left_open = os.open('/etc/hostname', os.O_RDONLY)
p = subprocess.Popen([verifier, '--serve-socket'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, pass_fds=[left_open])
digest = lambda h: b''.join(struct.pack('<I', int(h[i:i + 8], 16)) for i in range(0, 64, 8))
number = 0
def ask(claim, address=opening['address'], info=opening['info'], allowed=mask, keys=1):
    global number; number += 1
    p.stdin.write(b'VLV1' + struct.pack('<QIB', number, keys, allowed) + digest(address) + digest(info) + struct.pack('<I', len(claim)) + claim); p.stdin.flush()
    head = p.stdout.read(18); assert head[:4] == b'VLR1' and struct.unpack('<Q', head[4:12])[0] == number
    status, reason, detail = head[12], head[13], p.stdout.read(struct.unpack('<I', head[14:])[0]).decode()
    # leap-kernel takes nothing else for an answer.
    assert (status, reason, detail) == (0, 0, '') or status == 1 and 1 <= reason <= 7, (status, reason, detail)
    return status, reason, detail
changed = bytearray(claim); at = claim.index(b'"data":"') + 200000; changed[at] = ord('A') if changed[at] != ord('A') else ord('B')
flip = lambda h: ('0' if h[0] != '0' else '1') + h[1:]
for what, want, got in [
    ('the theorem', (0, 0), ask(claim)), ('again', (0, 0), ask(claim)),
    ('another address', (1, 7), ask(claim, address=flip(opening['address']))), ('another info', (1, 7), ask(claim, info=flip(opening['info']))),
    ('fewer axioms', (1, 7), ask(claim, allowed=mask & (mask - 1))), ('all axioms' , (1, 7) if mask != 7 else (0, 0), ask(claim, allowed=7)),
    ('an unknown axiom', (1, 7), ask(claim, allowed=mask | 8)), ('other keys', (1, 3), ask(claim, keys=2)),
    ('a changed proof', (1, 6), ask(bytes(changed))), ('half a claim', (1, 4), ask(claim[:len(claim) // 2])),
    ('no claim', (1, 1), ask(b'')), ('other kind', (1, 2), ask(claim.replace(b'"kind":"claim"', b'"kind":"publication"', 1))),
    ('other format', (1, 3), ask(claim.replace(b'"version":2', b'"version":1', 1))), ('another name', (1, 4), ask(claim.replace(b'"name":"', b'"name":"x', 1))),
    ('conditional', (1, 5), ask(claim.replace(b'"before":"4eb4', b'"before":"5eb4', 1))), ('the theorem at last', (0, 0), ask(claim))]:
    assert got[:2] == want, (what, want, got); print(f'{what}: {got[0]} {got[1]} {got[2][:110]}')
assert sorted(os.listdir(f'/proc/{p.pid}/fd')) == ['0', '1', '2'], 'what the verifier has open'; print('nothing open but its streams')
p.stdin.close(); assert p.wait() == 0
broken = subprocess.run([verifier, '--serve-socket'], input=b'XXXX' + bytes(81), stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
assert broken.returncode != 0 and not broken.stdout; print('a broken stream ends the process')
