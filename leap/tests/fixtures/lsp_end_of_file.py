"""LSP test: an elaborator of the end of the file runs once after each edit, on the text as it is, and what it declared at
an earlier end is gone. It also runs in files that only import it."""
import os
import subprocess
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

# A module whose elaborator logs at the end of the files that import it, and one whose elaborator leaves them to Lean's.
LOGS = """\
import Lean
open Lean Elab Command
@[command_elab Lean.Parser.Command.eoi] def atEnd : CommandElab := fun _ => do logInfo m!"end of {← getMainModule}"
"""
DECLINES = """\
import Lean
open Lean Elab Command
@[command_elab Lean.Parser.Command.eoi] def atEnd : CommandElab := fun _ => throwUnsupportedSyntax
"""
# Files that only import, the texts of their versions, and their messages: what comes after `#exit` is no part of a file.
EXIT = "import Logs\n#exit\n"
IMPORTING = [
    ("OfLogs", ["import Logs\n"], ["end of OfLogs"]),
    ("OfDeclines", ["import Declines\n"], []),
    ("Exits", [EXIT, EXIT + "#check Int\n", EXIT + "#check Int\n", EXIT + "#check Bool\n",
               EXIT + "#check Bool\nexample := nothing\n", EXIT + "-- x\n", EXIT],
     ["using 'exit' to interrupt Lean"]),
]

(project / "lakefile.toml").write_text('name = "Ends"\n[[lean_lib]]\nname = "Ends"\n'
    'roots = ["Logs", "Declines", "Main", "OfLogs", "OfDeclines", "Exits"]\n')
(project / "Logs.lean").write_text(LOGS)
(project / "Declines.lean").write_text(DECLINES)
subprocess.run([leap, "build", "--offline", "--no-olean", "+Logs", "+Declines"], cwd=project, check=True)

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
for name, texts, messages in IMPORTING:
    file = project / f"{name}.lean"
    opened = file.resolve().as_uri()
    for version, text in enumerate(texts, 1):
        file.write_text(text)
        if version == 1:
            client.did_open(opened, text, version)
        else:
            client.did_change(opened, version, [{"text": text}])
        client.wait_for_diagnostics(opened, version)
        found = [d["message"] for d in client.diagnostics.get(opened)]
        if found != messages:
            wrong.append((name, version, found))
client.close()
sys.exit("\n".join(map(str, wrong)) or None)
