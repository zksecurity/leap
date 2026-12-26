"""LSP test: an elaborator of the end of the file runs once after each edit, on the text as it is, and what it declared at
an earlier end is gone."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap, project = sys.argv[1], Path(sys.argv[2])

HEAD = """\
import Lean
open Lean Elab Command
@[command_elab Lean.Parser.Command.eoi] def atEnd : CommandElab := fun _ => do
  let early := (← getEnv).contains `hooked
  elabCommand (← `(theorem $(mkIdent `hooked) : True := trivial))
  let env ← getEnv
  let has (n : Name) : Nat := if env.contains n then 1 else 0
  logInfo m!"end: early {early}, first {has `first}, second {has `second}"
  if env.contains `forbidden then logError "forbidden is declared"
"""

FIRST, SECOND = "def first := 1\n", "def second := 2\n"
# The text of each version, what its end sees and whether it reports an error.
VERSIONS = [
    (HEAD, (0, 0), False),
    (HEAD + FIRST, (1, 0), False),
    (HEAD + FIRST + SECOND, (1, 1), False),
    (HEAD + FIRST + SECOND, (1, 1), False),
    (HEAD + SECOND, (0, 1), False),
    (HEAD + SECOND + "def forbidden := 3\n", (0, 1), True),
    (HEAD + SECOND + "example := hooked\n", (0, 1), True),
    (HEAD + SECOND + "-- a comment\n", (0, 1), False),
    (HEAD, (0, 0), False),
]

main = project / "Main.lean"
uri = main.resolve().as_uri()
client = LspClient([leap, "serve"], project, dict(os.environ))
client.start()
client.initialize(project.resolve().as_uri())
wrong = []
for version, (text, (first, second), error) in enumerate(VERSIONS, 1):
    main.write_text(text)
    if version == 1:
        client.did_open(uri, text, version)
    else:
        client.did_change(uri, version, [{"text": text}])
    client.wait_for_diagnostics(uri, version)
    found = client.diagnostics.get(uri)
    ends = [d["message"] for d in found if d["message"].startswith("end:")]
    errors = [d["message"] for d in found if d.get("severity") == 1]
    if ends != [f"end: early false, first {first}, second {second}"] or bool(errors) != error:
        wrong.append((version, ends, errors))
client.close()
sys.exit("\n".join(map(str, wrong)) or None)
