"""LSP test: commands that are still being typed. `lsp_half_typed.py LEAN DIRECTORY` cuts each command of lsp_half_typed.lean
after each of its words, with nothing below it or with the next command, and gives the states to servers of LEAN, each as an
edit of the one before. Prints as JSON how many states there were, and those after which the file's process ended or its server
gave no answer."""
import json
import os
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

LEAN, ROOT, SERVERS = sys.argv[1], Path(sys.argv[2]).resolve(), 8
COMMAND = re.compile(r"^(?=[a-z@#])(?!termination_by|decreasing_by)", re.M)


def states() -> list[tuple[str, str]]:
    text = Path(__file__).with_suffix(".lean").read_text()
    header, *commands = COMMAND.split(text)[1:]
    opened, *commands = commands
    header += opened
    cuts = [(i, command[: word.end()]) for i, command in enumerate(commands) for word in re.finditer(r"[\w.']+|[^\w\s]+", command)]
    return [(header + cut + "\n" + (commands[i + 1] if n % 2 and i + 1 < len(commands) else ""), cut) for n, (i, cut) in enumerate(cuts)]


def typed(part: int, texts: list[tuple[str, str]]) -> list:
    """The states that ended the process of a file, or got no answer."""
    client, failed, uri, version = None, [], (ROOT / f"Typed{part}.lean").as_uri(), 0
    for text, cut in texts:
        if client is None:
            client, version = LspClient([LEAN, "--server", "-Dserver.reportDelayMs=0"], ROOT, dict(os.environ), timeout=120), 1
            client.start()
            client.initialize(ROOT.as_uri())
            client.did_open(uri, text, version)
        else:
            version += 1
            client.did_change(uri, version, [{"text": text}])
        try:
            client.wait_for_diagnostics(uri, version)
            ended = [e for e in client.progress_events if any(p.get("kind") == 2 for p in e["processing"])]
        except (RuntimeError, TimeoutError) as error:
            ended = str(error)
        if ended:
            failed.append([cut[-200:], client.stderr_lines[-3:]])
            client.close()
            client = None
    if client is not None:
        client.close()
    return failed


texts = states()
with ThreadPoolExecutor(SERVERS) as pool:
    # Neighbouring states stay together, as they follow each other in an editor.
    size = -(-len(texts) // SERVERS)
    failed = list(pool.map(lambda part: typed(part, texts[part * size: (part + 1) * size]), range(SERVERS)))
print(json.dumps({"states": len(texts), "failed": [f for part in failed for f in part]}))
