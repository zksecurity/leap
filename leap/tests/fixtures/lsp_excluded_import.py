"""Open and re-enter a file whose import is excluded from the shared kernel."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap, workspace = map(Path, sys.argv[1:])
target = workspace / "App/RootExcl.lean"
uri = target.as_uri()
root = target.read_text()
root = root[root.index("open Lean\n"):]
client = LspClient(["bash", "-c", 'exec -a lake "$1" serve', "lake", str(leap)], workspace, timeout=240)
client.start()
try:
    client.initialize()
    for version, proof in enumerate(["Lean.trustCompiler", "exclVal", "Lean.trustCompiler"], 1):
        text = (
            "import Lean\nimport App.ExclWs\n"
            f"theorem fromExcluded : True := {proof}\n"
            "example : exclVal = 10 := rfl\n"
            "#check exclVal\n"
            + root
        )
        if version == 1:
            client.did_open(uri, text, version)
        else:
            client.did_change(uri, version, [{"text": text}])
        client.wait_for_diagnostics(uri, version)
        diagnostics = client.diagnostics.get(uri)
        errors = [d for d in diagnostics if d.get("severity") == 1]
        assert [d["range"]["start"]["line"] for d in errors] == ([2] if version == 2 else []), diagnostics
        assert any("exclVal : Nat" in d["message"] for d in diagnostics), diagnostics
    client.did_close(uri)
    assert client.shutdown_and_exit() == 0
finally:
    client.close()
    print("\n".join(client.stderr_lines), file=sys.stderr)
