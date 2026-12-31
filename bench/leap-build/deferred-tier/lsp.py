"""lsp.py FILE[@WORD]... [-- FILE[@WORD]...]: open the FILEs, of one workspace, in one language server (`lake serve` through leap, LEAP the
binary), those after `--` once the others are processed,
and print the messages of the diagnostics it publishes for each, one per line as `FILE: MESSAGE`, once each file is
processed or its worker ended (`FILE: fatal` for one that a fatal error ended), and what a hover on the last WORD of a FILE shows, as
`FILE: hover: TEXT`. It fails when a file is not processed, or a hover not answered, within ten minutes."""
import json, os, subprocess, sys, time

leap = os.environ['LEAP']
split = sys.argv.index('--') if '--' in sys.argv else len(sys.argv)
files = [p.partition('@') for p in sys.argv[1:split] + sys.argv[split + 1:]]
paths = [os.path.abspath(p) for p, _, _ in files]
uris = {'file://' + p: os.path.basename(p) for p in paths}
# argv[0] `lake`: leap serves as Lake's `lake serve`, as an editor starts it.
server = subprocess.Popen(['lake', 'serve'], executable=leap, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          cwd=os.path.dirname(paths[0]), start_new_session=True)


def send(msg):
    body = json.dumps(msg).encode()
    server.stdin.write(b'Content-Length: %d\r\n\r\n' % len(body) + body)
    server.stdin.flush()


def receive():
    length = None
    while True:
        line = server.stdout.readline()
        if not line:
            return None
        line = line.strip()
        if not line:
            break
        if line.lower().startswith(b'content-length:'):
            length = int(line.split(b':')[1])
    return json.loads(server.stdout.read(length))


send({'jsonrpc': '2.0', 'id': 0, 'method': 'initialize', 'params': {'processId': os.getpid(), 'rootUri': 'file://' + os.path.dirname(paths[0]), 'capabilities': {}}})
send({'jsonrpc': '2.0', 'method': 'initialized', 'params': {}})
def open_files(ps):
    for p in ps:
        send({'jsonrpc': '2.0', 'method': 'textDocument/didOpen', 'params': {'textDocument': {'uri': 'file://' + p, 'languageId': 'lean4', 'version': 1, 'text': open(p).read()}}})


open_files(paths[:split - 1])
later = paths[split - 1:]
deadline, diagnostics, done, fatal = time.time() + 600, {u: [] for u in uris}, set(), set()
while time.time() < deadline and len(done) < len(uris):
    msg = receive()
    if msg is None:
        break
    params = msg.get('params') or {}
    if msg.get('method') == 'textDocument/publishDiagnostics' and params.get('uri') in uris:
        diagnostics[params['uri']] = [d['message'] for d in params['diagnostics']]
    if msg.get('method') == '$/lean/fileProgress' and params['textDocument']['uri'] in uris:
        processing = params['processing']
        # Done: nothing left to process, or a fatal error (kind 2) over the file, whose diagnostics come before it.
        ended = any(p.get('kind') == 2 for p in processing)
        if not processing or ended:
            done.add(params['textDocument']['uri'])
        if ended:
            fatal.add(params['textDocument']['uri'])
        if later and len(done) == len(uris) - len(later):
            open_files(later)
            later = []
for uri in sorted(fatal):
    print(uris[uri] + ': fatal')
for uri, messages in diagnostics.items():
    for d in messages:
        print(uris[uri] + ': ' + d.replace('\n', ' '))
for path, (_, _, word) in zip(paths, files):
    if not word:
        continue
    before, _, _ = open(path).read().rpartition(word)
    place = {'line': before.count('\n'), 'character': len(before) - (before.rfind('\n') + 1)}
    send({'jsonrpc': '2.0', 'id': 2, 'method': 'textDocument/hover', 'params': {'textDocument': {'uri': 'file://' + path}, 'position': place}})
    while time.time() < deadline and (msg := receive()) is not None and msg.get('id') != 2:
        pass
    if msg is None or msg.get('id') != 2:
        sys.exit(f'lsp.py: no answer to the hover on {word}')
    print(uris['file://' + path] + ': hover: ' + json.dumps(msg.get('result'), ensure_ascii=False))
send({'jsonrpc': '2.0', 'id': 1, 'method': 'shutdown', 'params': None})
send({'jsonrpc': '2.0', 'method': 'exit', 'params': None})
try:
    server.wait(timeout=30)
except subprocess.TimeoutExpired:
    os.killpg(server.pid, 9)
if len(done) < len(uris):
    sys.exit('lsp.py: not processed: ' + ', '.join(sorted(uris[u] for u in uris if u not in done)))
