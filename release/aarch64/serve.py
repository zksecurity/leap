#!/usr/bin/env python3
"""release/aarch64/serve.py CACHES UPSTREAM PORT: the release server's directory of a Lean version as it will be once the
archives under CACHES (CACHES/cache-ID/LEAN/, each package's cache script's output) are published: a file that one of them
has, else what the server has already (a redirect to UPSTREAM). A cache script leaves no archive for a package whose
archive the server has, so CACHES can lack some or all of them. A request for one range of bytes gets that range, as from
the server: leap takes parts of a deferred pack so. Serves on 127.0.0.1:PORT, 0 for a free one, which it prints."""
import re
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
        size = (found[0] / path).stat().st_size
        asked = re.fullmatch(r"bytes=(\d+)-(\d*)", self.headers.get("Range", ""))
        if asked is None:
            self.directory = str(found[0])
            super().do_GET()
            return
        first, last = int(asked[1]), min(int(asked[2] or size - 1), size - 1)
        if first > last:
            self.send_response(416)
            self.send_header("Content-Range", f"bytes */{size}")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        self.send_response(206)
        self.send_header("Content-Range", f"bytes {first}-{last}/{size}")
        self.send_header("Content-Length", str(last - first + 1))
        self.end_headers()
        with open(found[0] / path, "rb") as f:
            f.seek(first)
            left = last - first + 1
            while left and (block := f.read(min(left, 1 << 20))):
                self.wfile.write(block)
                left -= len(block)

    def log_message(self, format: str, *args: Any) -> None:
        pass


def serve(caches: Path, upstream: str, port: int, lean: str | None = None) -> ThreadingHTTPServer:
    pattern = f"cache-*/{lean}" if lean else "cache-*/*"
    roots = sorted(p for p in caches.glob(pattern) if p.is_dir())
    return ThreadingHTTPServer(("127.0.0.1", port), partial(Handler, roots=roots, upstream=upstream.rstrip("/")))


if __name__ == "__main__":
    lean = sys.argv[4] if len(sys.argv) > 4 else None
    server = serve(Path(sys.argv[1]), sys.argv[2], int(sys.argv[3]), lean)
    print(server.server_address[1], flush=True)
    server.serve_forever()
