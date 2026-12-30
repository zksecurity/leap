"""What `#eval`s that draw random bytes print in the editor: one line for each opening of the file, in a server of its own."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap, project, file = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[2]) / sys.argv[3]
for _ in range(2):
    client = LspClient([leap, "serve"], project)
    client.start()
    try:
        client.initialize()
        client.did_open(file.resolve().as_uri(), file.read_text(), version=1)
        client.wait_for_diagnostics(file.resolve().as_uri(), 1)
        print(" ".join(d["message"].strip() for d in client.diagnostics.get(file.resolve().as_uri())))
        assert client.shutdown_and_exit() == 0
    finally:
        client.close()
