"""What a language server says of files that aren't open, in a project that is built: symbols of the workspace, references,
renames and calls. `lsp_references_of_unopened_files.py PROJECT COMMAND... [-- REBUILD...]` prints the answers as JSON. With
REBUILD, a command that changes and builds the project, it asks once, runs REBUILD beside the open server, tells the server of the
`.ilean` files that this made or changed, as an editor does, and asks again."""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

project, command = Path(sys.argv[1]), sys.argv[2:]
rebuild = None
if "--" in command:
    command, rebuild = command[:command.index("--")], command[command.index("--") + 1:]


def pos_of(text: str, needle: str, offset: int = 0) -> dict:
    idx = text.index(needle) + offset
    prefix = text[:idx]
    line = prefix.count("\n")
    last_nl = prefix.rfind("\n")
    return {"line": line, "character": idx if last_nl < 0 else idx - last_nl - 1}


def sort_locs(val, ws: Path):
    base = ws.resolve().as_uri()
    parent = ws.parent.resolve().as_uri()
    out = []
    for x in (val or []):
        uri = x["uri"]
        if uri.startswith(base):
            rel = "WS" + uri[len(base):]
        elif uri.startswith(parent):
            rel = "ROOT" + uri[len(parent):]
        else:
            rel = uri
        out.append((
            rel,
            x["range"]["start"]["line"], x["range"]["start"]["character"],
            x["range"]["end"]["line"], x["range"]["end"]["character"],
        ))
    return sorted(out)


def norm_rename(val, ws: Path):
    base = ws.resolve().as_uri()
    parent = ws.parent.resolve().as_uri()
    changes = (val or {}).get("changes") or {}
    out = {}
    for u, edits in changes.items():
        if u.startswith(base):
            rel = "WS" + u[len(base):]
        elif u.startswith(parent):
            rel = "ROOT" + u[len(parent):]
        else:
            rel = u
        out[rel] = sorted([
            (e["range"]["start"]["line"], e["range"]["start"]["character"],
             e["range"]["end"]["line"], e["range"]["end"]["character"], e["newText"])
            for e in edits
        ])
    return out


def answers(client: LspClient, main_uri: str, main_src: str) -> dict:
    def request(method: str, params: dict):
        response = client.request(method, params)
        assert "error" not in response, response
        return response.get("result")

    out = {}
    for query in ["unopenedCaller", "unopenedSecond", "pkgHelper"]:
        out[f"symbol {query}"] = sorted(
            (s["name"], s["location"]["range"]["start"]["line"], s["location"]["range"]["start"]["character"])
            for s in request("workspace/symbol", {"query": query}) or [] if query in s["name"])
    # A definition of the project, and one of the package beside it.
    for name in ["unopenedHelperVal", "pkgHelper"]:
        place = {"textDocument": {"uri": main_uri}, "position": pos_of(main_src, name, 2)}
        out[f"references {name}"] = sort_locs(request("textDocument/references", {**place, "context": {"includeDeclaration": True}}), project)
        out[f"rename {name}"] = norm_rename(request("textDocument/rename", {**place, "newName": "renamed"}), project)
        items = request("textDocument/prepareCallHierarchy", place) or []
        out[f"definition {name}"] = [(item["name"], item["range"]) for item in items]
        out[f"callers {name}"] = sorted((call["from"]["name"], len(call["fromRanges"]))
                                        for item in items for call in request("callHierarchy/incomingCalls", {"item": item}) or [])
    return out


main_file = project / "App/Main.lean"
source, uri = main_file.read_text(encoding="utf-8"), main_file.resolve().as_uri()
server = LspClient(command, project, env=None)
server.start()
try:
    server.initialize()
    server.did_open(uri, source, version=1)
    server.wait_for_diagnostics(uri, 1)
    server.request("$/lean/waitForILeans", {"uri": uri, "version": 1})
    result = answers(server, uri, source)
    if rebuild:
        files = lambda: {f: f.stat().st_mtime_ns for f in project.parent.rglob("*.ilean")}
        before = files()
        subprocess.run(rebuild, cwd=project, check=True, stdout=sys.stderr)
        after = files()
        changes = [{"uri": f.resolve().as_uri(), "type": 1 if f not in before else 2 if f in after else 3}
                   for f in sorted(before.keys() | after.keys()) if before.get(f) != after.get(f)]
        if changes:
            server.notify("workspace/didChangeWatchedFiles", {"changes": changes})
        result = answers(server, uri, source)
    server.did_close(uri)
    assert server.shutdown_and_exit() == 0
finally:
    server.close()
print(json.dumps(result, ensure_ascii=False))
