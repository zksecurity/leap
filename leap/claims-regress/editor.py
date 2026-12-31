"""editor.py LEAP PROJECT: what an editor shows for the files of claims-regress/demo in PROJECT: the hovers, and the notice
when a claim that the open file uses changes on disk, and only then."""
import json, os, queue, subprocess, sys, threading, time
leap, project = sys.argv[1], os.path.abspath(sys.argv[2])


class Editor:
    def __init__(self, name):
        self.path = f'{project}/Demo/{name}.lean'
        self.uri, self.text = f'file://{self.path}', open(self.path).read()
        self.server = subprocess.Popen([leap, 'serve'], cwd=project, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        self.messages, self.shown, self.last = queue.Queue(), [], 0
        threading.Thread(target=self.read, daemon=True).start()
        self.ask('initialize', {'processId': None, 'rootUri': f'file://{project}', 'capabilities': {}})
        self.send({'method': 'initialized', 'params': {}})
        self.send({'method': 'textDocument/didOpen', 'params': {'textDocument': {'uri': self.uri, 'languageId': 'lean4', 'version': 1, 'text': self.text}}})
        self.settle()

    def read(self):
        while line := self.server.stdout.readline():
            length = 0
            while line != b'\r\n':
                if line.lower().startswith(b'content-length'): length = int(line.split(b':')[1])
                line = self.server.stdout.readline()
            self.messages.put(json.loads(self.server.stdout.read(length)))

    def send(self, message):
        body = json.dumps({'jsonrpc': '2.0', **message}).encode()
        self.server.stdin.write(b'Content-Length: %d\r\n\r\n' % len(body) + body)
        self.server.stdin.flush()

    def ask(self, method, params):
        self.last += 1
        self.send({'id': self.last, 'method': method, 'params': params})
        end = time.time() + 120
        while time.time() < end:
            m = self.messages.get(timeout=120)
            if m.get('method') == 'textDocument/publishDiagnostics' and m['params']['uri'] == self.uri: self.shown = m['params']['diagnostics']
            if 'id' in m and 'method' in m: self.send({'id': m['id'], 'result': None})
            elif m.get('id') == self.last: return m.get('result')
        sys.exit(f'{self.path}: no answer to {method}')

    def settle(self): self.ask('textDocument/waitForDiagnostics', {'uri': self.uri, 'version': 1})

    def hover(self, word):
        at = self.text.index(word) + 1
        place = {'line': self.text.count('\n', 0, at), 'character': at - self.text.rfind('\n', 0, at) - 1}
        found = self.ask('textDocument/hover', {'textDocument': {'uri': self.uri}, 'position': place})
        return (found or {}).get('contents', {}).get('value')

    def notices(self, claim):
        self.shown = [d for d in self.shown if 'has changed' not in d['message']]
        self.send({'method': 'workspace/didChangeWatchedFiles', 'params': {'changes': [{'uri': f'file://{project}/Demo/{claim}', 'type': 2}]}})
        # The notice goes by another process than the answers do.
        for _ in range(10):
            time.sleep(0.1)
            self.settle()
        return [d['message'] for d in self.shown if 'has changed' in d['message']]


for name, words in {'Good': ['"', 'succinct'], 'Renamed': ['"'], 'Tactic': ['"', 'vlean_verify']}.items():
    editor = Editor(name)
    for word in words: print(f'== {name}: {word}\n{editor.hover(word)}')
    editor.server.kill()

claim, folder = f'{project}/Demo/double_even.vclaim', f'{project}/Demo/other'
good = open(claim).read()
os.mkdir(folder)
open(f'{folder}/double_even.vclaim', 'w').write('another claim of this name')
for name in ['Good', 'Macro']:
    editor = Editor(name)
    print(f'== {name}: changes')
    print('another claim of the same name:', editor.notices('other/double_even.vclaim'))
    open(claim, 'w').write(good)
    print('its claim, written as it was:', editor.notices('double_even.vclaim'))
    open(claim, 'w').write('something else')
    print('its claim:', editor.notices('double_even.vclaim'))
    open(claim, 'w').write(good)
    editor.server.kill()
