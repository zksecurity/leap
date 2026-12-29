"""LSP test: files of libraries with plugins. `lsp_plugins.py DIRECTORY SERVER...` opens the files of the project in DIRECTORY
with the server, each with a line added that a plugin's linter has something to say about, and prints their messages as JSON."""
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

FILES = {"Opts.lean": "def bar := 3\n", "Opts/Good.lean": "def bar := 3\n", "FromDep.lean": "def foo := 3\n", "Imports.lean": "def foo := 3\n",
         "Mod.lean": "def e := 1\n", "Words/Default.lean": "def foo := 3\n"}

root = Path(sys.argv[1]).resolve()
client = LspClient(sys.argv[2:], root, {k: v for k, v in os.environ.items() if k != "LEAN_PATH"})
client.start()
try:
    client.initialize(root.as_uri())
    out = {}
    for file, line in FILES.items():
        uri = (root / file).as_uri()
        client.did_open(uri, (root / file).read_text() + line, 1)
        client.wait_for_diagnostics(uri, 1)
        out[file] = sorted([d["range"]["start"]["line"], d["range"]["start"]["character"], d["severity"], d["message"].strip()]
                           for d in client.diagnostics.get(uri))
    print(json.dumps(out, ensure_ascii=False))
finally:
    client.close()
