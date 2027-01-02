"""serve.py DIR PORT READY LOG [CORRUPT]: an HTTP server of DIR at PORT (any free one for 0) that answers range requests
(`Range: bytes=A-B`, or several, each a part of its answer), as the leap cache's server does; the port it listens at in READY once it does, and a line per
request in LOG. With CORRUPT, a byte
in the middle of each answer of a `*.deferred` file is flipped: a server of whose deferred suffixes, one frame's
for several modules, one at least is not the one its record names.
While the file LOG.silent is there, whose text is a part of a path, the first request for such a path takes it away and gets no answer for two minutes."""
import http.server, os, sys, time

root, port, ready, log = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
corrupt = len(sys.argv) > 5


class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        with open(log, 'a') as f:
            f.write(self.path + '\n')
        try:
            with open(log + '.silent') as f:
                silent = f.read().strip() in self.path
            if silent:
                os.remove(log + '.silent')
                time.sleep(120)
                return
        except FileNotFoundError:
            pass
        path = os.path.join(root, self.path.lstrip('/'))
        if not os.path.isfile(path):
            self.send_error(404)
            return
        data = open(path, 'rb').read()
        status, body, headers = 200, data, {}
        spec = self.headers.get('Range')
        if spec and spec.startswith('bytes='):
            ranges = [(int(a), int(b) if b else len(data) - 1) for a, b in (r.split('-') for r in spec[len('bytes='):].split(','))]
            parts = [(f'bytes {a}-{b}/{len(data)}', data[a:b + 1]) for a, b in ranges]
            status = 206
            if len(parts) == 1:
                headers['Content-Range'], body = parts[0]
            else:
                headers['Content-Type'] = 'multipart/byteranges; boundary=part'
                body = b''.join(b'\r\n--part\r\nContent-Range: %s\r\n\r\n%s' % (r.encode(), d) for r, d in parts) + b'\r\n--part--\r\n'
        if corrupt and path.endswith('.deferred') and body:
            body = bytearray(body)
            body[len(body) // 2] ^= 0xff
            body = bytes(body)
        self.send_response(status)
        for header in headers.items():
            self.send_header(*header)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass


server = http.server.ThreadingHTTPServer(('127.0.0.1', port), Handler)
with open(ready + '.tmp', 'w') as f:
    f.write(str(server.server_address[1]))
os.rename(ready + '.tmp', ready)
server.serve_forever()
