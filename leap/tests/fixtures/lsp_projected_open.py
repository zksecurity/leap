"""End-to-end LSP check for opening and editing files over projected dependency and ws-kernel images."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

lake_bin = sys.argv[1]
project_dir = Path(sys.argv[2])
target_rel = sys.argv[3]
in_image_rel = sys.argv[4] if len(sys.argv) > 4 else None
stderr_path = Path(sys.argv[5]) if len(sys.argv) > 5 else None


def encode(msg: dict) -> bytes:
    body = json.dumps(msg).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def read_msg(stream) -> dict:
    length = None
    while True:
        line = stream.readline()
        if not line:
            raise EOFError("LSP server closed stdout unexpectedly")
        if line in (b"\r\n", b"\n"):
            break
        if line.lower().startswith(b"content-length:"):
            length = int(line.split(b":", 1)[1].strip())
    assert length is not None, "missing Content-Length header"
    return json.loads(stream.read(length).decode("utf-8"))


def find_pos(text: str, needle: str) -> dict:
    idx = text.index(needle)
    before = text[:idx]
    line = before.count("\n")
    col = len(before.split("\n")[-1].encode("utf-16-le")) // 2
    return {"line": line, "character": col}


class Client:
    def __init__(self, proc: subprocess.Popen):
        self.proc = proc
        self.next_id = 1
        self.diags: dict[tuple[str, int], list[dict]] = {}

    def send(self, msg: dict):
        self.proc.stdin.write(encode(msg))
        self.proc.stdin.flush()

    def request(self, method: str, params) -> dict:
        rid = self.next_id
        self.next_id += 1
        self.send({"jsonrpc": "2.0", "id": rid, "method": method, "params": params})
        while True:
            msg = read_msg(self.proc.stdout)
            self._record(msg)
            if msg.get("id") == rid:
                return msg

    def _record(self, msg: dict):
        if msg.get("method") == "textDocument/publishDiagnostics":
            p = msg.get("params", {})
            uri = p.get("uri")
            ver = p.get("version")
            if uri is not None and ver is not None:
                key = (uri, ver)
                if p.get("isIncremental"):
                    self.diags.setdefault(key, []).extend(p.get("diagnostics", []))
                else:
                    self.diags[key] = list(p.get("diagnostics", []))

    def wait_done(self, target_uri: str, version: int, timeout: float = 120.0) -> list[dict]:
        deadline = time.monotonic() + timeout
        while True:
            if time.monotonic() > deadline:
                raise TimeoutError(f"timeout waiting for fileProgress done on {target_uri} v{version}")
            msg = read_msg(self.proc.stdout)
            self._record(msg)
            if msg.get("method") == "$/lean/fileProgress":
                p = msg.get("params", {})
                td = p.get("textDocument", {})
                if td.get("uri") == target_uri and td.get("version") == version and p.get("processing") == []:
                    return self.diags.get((target_uri, version), [])


def errors_only(diags: list[dict]) -> list[dict]:
    return [d for d in diags if d.get("severity") == 1]


stderr_file = open(stderr_path, "wb") if stderr_path is not None else subprocess.PIPE
proc = subprocess.Popen(
    [lake_bin, "serve"],
    cwd=str(project_dir),
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=stderr_file,
)
try:
    c = Client(proc)
    init = c.request(
        "initialize",
        {
            "processId": os.getpid(),
            "rootUri": project_dir.resolve().as_uri(),
            "capabilities": {
                "lean": {
                    "incrementalDiagnosticSupport": True,
                    "silentDiagnosticSupport": True,
                    "rpcWireFormat": "v1",
                }
            },
            "initializationOptions": {"hasWidgets": True},
        },
    )
    assert "error" not in init, init
    c.send({"jsonrpc": "2.0", "method": "initialized", "params": {}})

    target_path = project_dir / target_rel
    target_uri = target_path.resolve().as_uri()
    v1 = target_path.read_text(encoding="utf-8")
    c.send({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": target_uri,
                "languageId": "lean4",
                "version": 1,
                "text": v1,
            }
        },
    })
    d1 = c.wait_done(target_uri, 1)
    assert not errors_only(d1), f"unexpected errors on v1: {d1}"

    goal = c.request(
        "$/lean/plainGoal",
        {"textDocument": {"uri": target_uri}, "position": find_pos(v1, "rfl")},
    )
    assert "error" not in goal and goal.get("result") and goal["result"].get("goals"), goal

    hover = c.request(
        "textDocument/hover",
        {"textDocument": {"uri": target_uri}, "position": find_pos(v1, "b0 + z0")},
    )
    assert "error" not in hover and hover.get("result") and hover["result"].get("contents"), hover

    # Edit v2: add a theorem referencing both the permuted dependency (`Lib.A` via `b0`, `b1`) and `Lib.Z0`.
    v2 = v1 + "\npublic theorem edited : b0 + z0 + b1 = 85 := by\n  rfl\n"
    c.send({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": {"uri": target_uri, "version": 2},
            "contentChanges": [{"text": v2}],
        },
    })
    d2 = c.wait_done(target_uri, 2)
    assert not errors_only(d2), f"unexpected errors on v2: {d2}"

    # Edit v3: introduce an error, then v4: fix it back to force kernel rollback + `begin_module(self.native_module)`.
    v3 = v1 + "\npublic theorem edited : b0 + z0 = 999 := by\n  rfl\n"
    c.send({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": {"uri": target_uri, "version": 3},
            "contentChanges": [{"text": v3}],
        },
    })
    d3 = c.wait_done(target_uri, 3)
    assert errors_only(d3), f"expected error on v3, got: {d3}"

    v4 = v2
    c.send({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": {"uri": target_uri, "version": 4},
            "contentChanges": [{"text": v4}],
        },
    })
    d4 = c.wait_done(target_uri, 4)
    assert not errors_only(d4), f"unexpected errors on v4 after rollback: {d4}"

    if in_image_rel:
        in_path = project_dir / in_image_rel
        in_uri = in_path.resolve().as_uri()
        iv1 = in_path.read_text(encoding="utf-8")
        c.send({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": in_uri,
                    "languageId": "lean4",
                    "version": 1,
                    "text": iv1,
                }
            },
        })
        id1 = c.wait_done(in_uri, 1)
        assert not errors_only(id1), f"unexpected errors on in-image file v1: {id1}"
        iv2 = iv1 + "\npublic theorem editedInImage : a = 42 := by\n  rfl\n"
        c.send({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": in_uri, "version": 2},
                "contentChanges": [{"text": iv2}],
            },
        })
        id2 = c.wait_done(in_uri, 2)
        assert not errors_only(id2), f"unexpected errors on in-image file v2: {id2}"

    shut = c.request("shutdown", None)
    assert "error" not in shut, shut
    c.send({"jsonrpc": "2.0", "method": "exit", "params": {}})
    rc = proc.wait(timeout=15)
    assert rc == 0, f"server exited with {rc}"
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait(timeout=5)
    if stderr_path is not None:
        stderr_file.close()
