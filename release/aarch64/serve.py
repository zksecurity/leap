#!/usr/bin/env python3
"""release/aarch64/serve.py CACHES UPSTREAM PORT: the release server's directory of a Lean version as it will be once the
archives under CACHES (CACHES/cache-ID/LEAN/, each package's cache script's output) are published: a file that one of them
has, else what the server has already (a redirect to UPSTREAM). A cache script leaves no archive for a package whose
archive the server has, so CACHES can lack some or all of them. Serves on 127.0.0.1:PORT, 0 for a free one, which it prints."""
import sys
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import unquote, urlsplit


class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *args: Any, roots: list[Path], upstream: str, **kwargs: Any) -> None:
        self.roots, self.upstream = roots, upstream
        super().__init__(*args, **kwargs)

    def do_GET(self) -> None:
        path = unquote(urlsplit(self.path).path).lstrip("/")
        found = [root for root in self.roots if ".." not in Path(path).parts and (root / path).is_file()]
        if not found:
            self.send_response(302)
            self.send_header("Location", f"{self.upstream}/{path}")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        self.directory = str(found[0])
        super().do_GET()

    def log_message(self, format: str, *args: Any) -> None:
        pass


def serve(caches: Path, upstream: str, port: int) -> ThreadingHTTPServer:
    roots = sorted(p for p in caches.glob("cache-*/*") if p.is_dir())
    return ThreadingHTTPServer(("127.0.0.1", port), partial(Handler, roots=roots, upstream=upstream.rstrip("/")))


if __name__ == "__main__":
    server = serve(Path(sys.argv[1]), sys.argv[2], int(sys.argv[3]))
    print(server.server_address[1], flush=True)
    server.serve_forever()
