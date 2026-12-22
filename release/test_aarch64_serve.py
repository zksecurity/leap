"""Tests of release/aarch64/serve.py: python3 -B -m unittest discover -s release -p 'test_*.py'."""
import importlib.util
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer
from pathlib import Path

_spec = importlib.util.spec_from_file_location("serve", Path(__file__).parent / "aarch64/serve.py")
assert _spec is not None and _spec.loader is not None
serve = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(serve)


class ServeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def start(self, server: ThreadingHTTPServer) -> str:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        return f"http://127.0.0.1:{server.server_address[1]}"

    def url(self, published: dict[str, str], made: dict[str, str]) -> str:
        """The server's files PUBLISHED, and the archives' files MADE by this run."""
        for root, files in ((self.tmp / "server/cache-all/4.37.0", published), (self.tmp / "caches", made)):
            root.mkdir(parents=True)
            for name, text in files.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)
        upstream = self.start(serve.serve(self.tmp / "server", "http://127.0.0.1:9", 0))
        return self.start(serve.serve(self.tmp / "caches", upstream, 0))

    def get(self, url: str) -> str:
        with urllib.request.urlopen(url, timeout=10) as answer:
            text: str = answer.read().decode()
            return text

    def test_some_archives_are_on_the_server_already(self) -> None:
        url = self.url({"f/manifests/old": "published"}, {"cache-old/old.log": "", "cache-new/4.37.0/f/manifests/new": "made"})
        self.assertEqual(self.get(f"{url}/f/manifests/new"), "made")
        self.assertEqual(self.get(f"{url}/f/manifests/old"), "published")

    def test_all_archives_are_on_the_server_already(self) -> None:
        url = self.url({"f/manifests/old": "published"}, {"cache-old/old.log": ""})
        self.assertEqual(self.get(f"{url}/f/manifests/old"), "published")

    def test_a_file_neither_has(self) -> None:
        url = self.url({}, {"cache-new/4.37.0/f/x": "made"})
        for path in ("f/y", "../cache-new/4.37.0/f/x"):
            with self.subTest(path), self.assertRaises(urllib.error.URLError):
                self.get(f"{url}/{path}")


if __name__ == "__main__":
    unittest.main()
