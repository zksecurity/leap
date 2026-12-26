"""LSP test: after each edit, an edited term elaborator and an edited command elaborator run their current code."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap, project = sys.argv[1], Path(sys.argv[2])

TEXT = """\
import Lean
open Lean Elab Command Term
def unchanged := 5
elab "current" : term => return mkNatLit N
elab "declare" : command => do
  logInfo "version N"
  elabCommand (← `(def $(mkIdent `declared) : Nat := $(Syntax.mkNatLit N)))
declare
#eval (current, declared, "version N")
example : declared = N := rfl
example : current = N := rfl
"""

main = project / "Main.lean"
uri = main.resolve().as_uri()
client = LspClient([leap, "serve"], project, dict(os.environ))
client.start()
client.initialize(project.resolve().as_uri())
wrong = []
# The fourth version has the first one's text again.
for version, n in enumerate([1, 2, 3, 1, 5, 6], 1):
    text = TEXT.replace("N\n", f"{n}\n").replace("mkNatLit N)", f"mkNatLit {n})").replace("version N", f"version {n}").replace("= N ", f"= {n} ")
    main.write_text(text)
    if version == 1:
        client.did_open(uri, text, version)
    else:
        client.did_change(uri, version, [{"text": text}])
    client.wait_for_diagnostics(uri, version)
    found = client.diagnostics.get(uri)
    messages = [d["message"] for d in found]
    expected = {f"version {n}", f'({n}, {n}, "version {n}")'}
    if not expected <= set(messages) or any(d.get("severity") == 1 for d in found):
        wrong.append((version, n, messages))
client.close()
sys.exit("\n".join(map(str, wrong)) or None)
