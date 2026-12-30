"""LSP test: `lsp_first_open.py FILE SERVER...` opens FILE of the project in the current directory with the server, and prints its
messages as JSON."""
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

root = Path.cwd().resolve()
file = root / sys.argv[1]
client = LspClient(sys.argv[2:], root, dict(os.environ))
client.start()
try:
    client.initialize(root.as_uri())
    client.did_open(file.as_uri(), file.read_text(), 1)
    client.wait_for_diagnostics(file.as_uri(), 1, timeout=300)
    print(json.dumps([d["message"].strip() for d in client.diagnostics.get(file.as_uri())]))
finally:
    client.close()
