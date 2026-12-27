"""LSP test: files of one project opened at the same time, while the server still builds what each imports (#1087): a module
of the project and one of its package, which no other file imports. `lsp_files_opened_together.py LEAN DIRECTORY` makes the
project in DIRECTORY, opens its files in one server, then changes what they import and opens them again with a server for
each, and prints the messages of each opening as JSON."""
import json
import os
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

FILES = range(8)
LEAN, ROOT = sys.argv[1], Path(sys.argv[2]).resolve()
PACKAGE = 'name = "dep"\n[[lean_lib]]\nname = "Dep"\n'
PROJECT = 'name = "app"\n[[require]]\nname = "dep"\npath = "dep"\n[[lean_lib]]\nname = "App"\n'


def write(file: str, text: str) -> None:
    (ROOT / file).parent.mkdir(parents=True, exist_ok=True)
    (ROOT / file).write_text(text)


def write_imports(value: int) -> None:
    for k in FILES:
        write(f"dep/Dep/P{k}.lean", f"def package{k} := {value}\n")
        write(f"App/M{k}.lean", f"import Dep.P{k}\ndef project{k} := package{k} + {k}\n")


def start() -> LspClient:
    # Each file has a dependency set of its own to prepare, all at the same time.
    client = LspClient([LEAN, "--server"], ROOT, dict(os.environ), timeout=900)
    client.start()
    client.initialize(ROOT.as_uri())
    return client


def messages(clients: list[LspClient]) -> list[list[str]]:
    """The messages of each file, opened in its client."""
    uris = [(ROOT / f"Open{k}.lean").as_uri() for k in FILES]
    for k, (client, uri) in enumerate(zip(clients, uris)):
        client.did_open(uri, f"import App.M{k}\n#eval project{k}\n", 1, "once")
    with ThreadPoolExecutor(len(FILES)) as pool:
        list(pool.map(lambda c, uri: c.wait_for_diagnostics(uri, 1), clients, uris))
    return [[d["message"].strip().replace(str(ROOT), "ROOT") for d in c.diagnostics.get(uri)] for c, uri in zip(clients, uris)]


write("lakefile.toml", PROJECT)
write("dep/lakefile.toml", PACKAGE)
for project in ["", "dep/"]:
    write(f"{project}lean-toolchain", os.environ["TOOLCHAIN"] + "\n")
opened = {}
for name, value, servers in [("one server", 100, 1), ("a server for each file", 200, len(FILES))]:
    write_imports(value)
    clients = [start() for _ in range(servers)]
    try:
        opened[name] = messages(clients * (len(FILES) // servers))
    finally:
        for client in clients:
            client.close()
print(json.dumps(opened, ensure_ascii=False))
