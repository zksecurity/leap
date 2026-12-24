"""End-to-end LSP check that interactive requests answer promptly before trailing work."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

lake_bin, project_dir = sys.argv[1], Path(sys.argv[2])
example_path = project_dir / "Example.lean"
uri = example_path.resolve().as_uri()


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
        self.events: list[dict] = []

    def send(self, msg: dict):
        self.proc.stdin.write(encode(msg))
        self.proc.stdin.flush()

    def send_batch(self, msgs: list[dict]):
        self.proc.stdin.write(b"".join(encode(m) for m in msgs))
        self.proc.stdin.flush()

    def next_req_id(self) -> int:
        rid = self.next_id
        self.next_id += 1
        return rid

    def request(self, method: str, params) -> dict:
        rid = self.next_req_id()
        self.send({"jsonrpc": "2.0", "id": rid, "method": method, "params": params})
        while True:
            msg = read_msg(self.proc.stdout)
            self.events.append(msg)
            if msg.get("id") == rid:
                return msg

    def wait_until(self, pred, timeout: float = 120.0) -> list[dict]:
        seen = []
        deadline = time.monotonic() + timeout
        while True:
            if time.monotonic() > deadline:
                raise TimeoutError(f"timeout waiting for LSP condition; saw {len(seen)} messages")
            msg = read_msg(self.proc.stdout)
            self.events.append(msg)
            seen.append(msg)
            if pred(msg, seen):
                return seen


def is_progress_done(msg: dict, target_uri: str, version: int) -> bool:
    if msg.get("method") != "$/lean/fileProgress":
        return False
    p = msg.get("params", {})
    td = p.get("textDocument", {})
    return td.get("uri") == target_uri and td.get("version") == version and p.get("processing") == []


pad_lines = [f"def pad{i:02d} : Nat := {i}" for i in range(30)]
base_text = "\n".join([
    "def fastVal : Nat := 1",
    "",
    "theorem fastGoal : fastVal = 1 := by",
    "  rfl",
    "",
    *pad_lines,
    "",
    "def midVal : Nat := 1",
    "",
    "theorem midGoal : midVal = 1 := by",
    "  rfl",
    "",
    "def tailVal : Nat := 1",
    "",
    "theorem eofGoal : tailVal = 1 := by",
    "  rfl",
    "",
])
example_path.write_text(base_text, encoding="utf-8")

proc = subprocess.Popen(
    [lake_bin, "serve"],
    cwd=str(project_dir),
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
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
    c.send({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "lean4",
                "version": 1,
                "text": base_text,
            }
        },
    })
    rpc_conn = c.request("$/lean/rpc/connect", {"uri": uri})
    assert "error" not in rpc_conn, rpc_conn
    session_id = rpc_conn["result"]["sessionId"]
    c.wait_until(lambda m, _: is_progress_done(m, uri, 1))
    ileans1 = c.request("$/lean/waitForILeans", {"uri": uri, "version": 1})
    assert "error" not in ileans1, ileans1

    # Case 1: edit below fastGoal, adding a heavier tail command, and query fastGoal + midGoal
    # in the same batch; all four interactive responses must arrive before v2 fileProgress done.
    v2_text = base_text.replace(
        "def midVal : Nat := 1\n\ntheorem midGoal : midVal = 1 := by\n  rfl\n\ndef tailVal : Nat := 1",
        "\n".join([
            "def midVal : Nat := 2",
            "",
            "theorem midGoal : midVal = 2 := by",
            "  rfl",
            "",
            "def slowTail : Nat :=",
            "  let rec go : Nat → Nat → Nat",
            "    | 0, acc => acc",
            "    | n + 1, acc => go n (acc + 1)",
            "  go 12000 0",
            "",
            "theorem slowTailEq : slowTail = 12000 := by",
            "  decide",
            "",
            "def tailVal : Nat := 1",
        ]),
        1,
    )
    fast_goal_pos = find_pos(v2_text, "rfl\n\ndef pad00")
    fast_hover_pos = find_pos(v2_text, "fastVal = 1")
    mid_goal_pos = find_pos(v2_text, "rfl\n\ndef slowTail")

    id_goal = c.next_req_id()
    id_rpc_goal = c.next_req_id()
    id_hover = c.next_req_id()
    id_comp = c.next_req_id()
    id_mid_goal = c.next_req_id()

    c.send_batch([
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": uri, "version": 2},
                "contentChanges": [{"text": v2_text}],
            },
        },
        {
            "jsonrpc": "2.0",
            "id": id_goal,
            "method": "$/lean/plainGoal",
            "params": {"textDocument": {"uri": uri}, "position": fast_goal_pos},
        },
        {
            "jsonrpc": "2.0",
            "id": id_rpc_goal,
            "method": "$/lean/rpc/call",
            "params": {
                "textDocument": {"uri": uri},
                "position": fast_goal_pos,
                "sessionId": session_id,
                "method": "Lean.Widget.getInteractiveGoals",
                "params": {"textDocument": {"uri": uri}, "position": fast_goal_pos},
            },
        },
        {
            "jsonrpc": "2.0",
            "id": id_hover,
            "method": "textDocument/hover",
            "params": {"textDocument": {"uri": uri}, "position": fast_hover_pos},
        },
        {
            "jsonrpc": "2.0",
            "id": id_comp,
            "method": "textDocument/completion",
            "params": {"textDocument": {"uri": uri}, "position": fast_goal_pos},
        },
        {
            "jsonrpc": "2.0",
            "id": id_mid_goal,
            "method": "$/lean/plainGoal",
            "params": {"textDocument": {"uri": uri}, "position": mid_goal_pos},
        },
    ])

    req_ids = {id_goal, id_rpc_goal, id_hover, id_comp, id_mid_goal}
    got: dict[int, dict] = {}
    order: list[str] = []
    done_seen = False
    while not (done_seen and req_ids.issubset(got.keys())):
        msg = read_msg(proc.stdout)
        rid = msg.get("id")
        if rid in req_ids:
            got[rid] = msg
            order.append(f"resp:{rid}")
        elif is_progress_done(msg, uri, 2):
            done_seen = True
            order.append("done:v2")

    for rid in (id_goal, id_rpc_goal, id_hover, id_comp, id_mid_goal):
        assert "error" not in got[rid], f"request {rid} failed: {got[rid]}"
    assert got[id_goal]["result"] and got[id_goal]["result"].get("goals"), got[id_goal]
    assert got[id_rpc_goal]["result"] and got[id_rpc_goal]["result"].get("goals"), got[id_rpc_goal]
    assert got[id_hover]["result"] and got[id_hover]["result"].get("contents"), got[id_hover]
    comp_res = got[id_comp]["result"]
    assert comp_res and (isinstance(comp_res, list) and len(comp_res) > 0 or comp_res.get("items")), got[id_comp]
    assert got[id_mid_goal]["result"] and got[id_mid_goal]["result"].get("goals"), got[id_mid_goal]

    done_idx = order.index("done:v2")
    for rid in (id_goal, id_rpc_goal, id_hover, id_comp, id_mid_goal):
        assert order.index(f"resp:{rid}") < done_idx, (
            f"interactive request {rid} waited for fileProgress done: order={order}"
        )

    # Case 2: EOF edit followed immediately by interactive queries; verify queries succeed and
    # waitForILeans completes afterward (background step_module_refs resumes after yielding).
    v3_text = base_text.replace("theorem eofGoal : tailVal = 1 := by\n  rfl", "theorem eofGoal : tailVal = 1 := by\n  exact rfl", 1)
    eof_goal_pos = find_pos(v3_text, "exact rfl")
    c.send({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": {"uri": uri, "version": 3},
            "contentChanges": [{"text": v3_text}],
        },
    })
    eof_rpc = c.request(
        "$/lean/rpc/call",
        {
            "textDocument": {"uri": uri},
            "position": eof_goal_pos,
            "sessionId": session_id,
            "method": "Lean.Widget.getInteractiveGoals",
            "params": {"textDocument": {"uri": uri}, "position": eof_goal_pos},
        },
    )
    assert "error" not in eof_rpc and eof_rpc["result"] and eof_rpc["result"].get("goals"), eof_rpc
    ileans3 = c.request("$/lean/waitForILeans", {"uri": uri, "version": 3})
    assert "error" not in ileans3, ileans3

    # Case 3: diagnostic-dependent RPC call (`getInteractiveDiagnostics`) still reports errors.
    v4_text = base_text.replace("theorem eofGoal : tailVal = 1 := by\n  rfl", "theorem eofGoal : tailVal = 2 := by\n  rfl", 1)
    c.send({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": {"uri": uri, "version": 4},
            "contentChanges": [{"text": v4_text}],
        },
    })
    c.wait_until(lambda m, _: is_progress_done(m, uri, 4))
    diags_rpc = c.request(
        "$/lean/rpc/call",
        {
            "textDocument": {"uri": uri},
            "position": {"line": 0, "character": 0},
            "sessionId": session_id,
            "method": "Lean.Widget.getInteractiveDiagnostics",
            "params": {},
        },
    )
    assert "error" not in diags_rpc and diags_rpc["result"], diags_rpc

    shut = c.request("shutdown", None)
    assert "error" not in shut, shut
    c.send({"jsonrpc": "2.0", "method": "exit", "params": {}})
    rc = proc.wait(timeout=15)
    assert rc == 0, f"server exited with {rc}: {proc.stderr.read().decode('utf-8', 'replace')}"
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait(timeout=5)
