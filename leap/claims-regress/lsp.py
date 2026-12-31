"""An editor, as far as leap's language server sees one."""
import json, queue, subprocess, threading


class Editor:
    """The language server that COMMAND starts, for the project PROJECT with a folder `dir` and an environment `env`."""
    def __init__(self, project, *command):
        self.project, self.shown, self.messages, self.last = project, {}, queue.Queue(), 0
        self.server = subprocess.Popen(command, cwd=project.dir, env=project.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        threading.Thread(target=self.read, daemon=True).start()
        self.ask('initialize', {'processId': None, 'rootUri': f'file://{project.dir}', 'capabilities': {}})
        self.send({'method': 'initialized', 'params': {}})

    def __enter__(self): return self
    def __exit__(self, *_): self.server.kill(); self.server.wait()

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
        while True:
            m = self.messages.get(timeout=300)
            if m.get('method') == 'textDocument/publishDiagnostics': self.shown[m['params']['uri']] = m['params']['diagnostics']
            if 'id' in m and 'method' in m: self.send({'id': m['id'], 'result': None})
            elif m.get('id') == self.last: return m.get('result')

    def open(self, file, text=None):
        """The file as it is on disk, and then the text TEXT in place of it, which is not saved."""
        uri = f'file://{self.project.dir}/{file}'
        self.send({'method': 'textDocument/didOpen', 'params': {'textDocument': {'uri': uri, 'languageId': 'lean4', 'version': 1, 'text': (self.project.dir / file).read_text()}}})
        self.ask('textDocument/waitForDiagnostics', {'uri': uri, 'version': 1})
        if text is not None:
            self.send({'method': 'textDocument/didChange', 'params': {'textDocument': {'uri': uri, 'version': 2}, 'contentChanges': [{'text': text}]}})
            self.ask('textDocument/waitForDiagnostics', {'uri': uri, 'version': 2})
        return self.shown.get(uri, [])

    def shows(self, wants, file, text=None):
        """WANTS and no error, on the file that is opened."""
        shown = self.open(file, text)
        assert any(wants in d['message'] for d in shown) and all(d['severity'] != 1 for d in shown), f'{file} in an editor: {json.dumps(shown, indent=1)}'
