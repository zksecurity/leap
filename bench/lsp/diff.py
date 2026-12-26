#!/usr/bin/env python3
"""Differential LSP test harness comparing stock Lean's server against leap's.

Spawns stock (`lean --server` or `lake serve -- <dir>`) and leap on the same
workspace/files, replays scripted JSON-RPC 2.0 sessions (with vscode-lean4's
exact capabilities and initializationOptions), compares responses, diagnostics,
and fileProgress notifications, and reports edit-to-diagnostics latency.
"""

from __future__ import annotations

import argparse
import json
import os
import queue
import re
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any


VSCODE_INIT_OPTIONS = {"hasWidgets": True}
VSCODE_CLIENT_CAPABILITIES = {
    "textDocument": {
        "publishDiagnostics": {"relatedInformation": True},
        "hover": {"contentFormat": ["markdown", "plaintext"]},
        "definition": {"linkSupport": True},
    },
    "workspace": {
        "didChangeWatchedFiles": {"dynamicRegistration": True},
    },
    "lean": {
        "incrementalDiagnosticSupport": True,
        "silentDiagnosticSupport": True,
        "rpcWireFormat": "v1",
    },
}

UNIQ_RE = re.compile(r"\b(_uniq|m)\.\d+(\.\d+)*\b")
LEAN_VERSION_RE = re.compile(r"version ([^,\s]+)")


def path_to_uri(path: Path) -> str:
    return path.resolve().as_uri()


def utf16_len(s: str) -> int:
    return len(s.encode("utf-16-le")) // 2


def lsp_encode(msg: dict[str, Any]) -> bytes:
    body = json.dumps(msg, separators=(",", ":")).encode("utf-8")
    header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
    return header + body


def lsp_read_message(stream) -> dict[str, Any] | None:
    content_length = None
    while True:
        line = stream.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        decoded = line.decode("ascii", errors="replace").strip()
        if decoded.lower().startswith("content-length:"):
            content_length = int(decoded.split(":", 1)[1].strip())
    if content_length is None:
        raise RuntimeError("LSP frame missing Content-Length header")
    body = stream.read(content_length)
    if len(body) != content_length:
        return None
    return json.loads(body.decode("utf-8"))


class DiagnosticAccumulator:
    """Replicates vscode-lean4's LeanClientDiagnosticCollection accumulation."""

    def __init__(self) -> None:
        self.by_uri: dict[str, list[dict[str, Any]]] = {}
        self.version_by_uri: dict[str, int | None] = {}
        self.raw_events: list[dict[str, Any]] = []

    def apply(self, params: dict[str, Any]) -> None:
        self.raw_events.append(params)
        uri = params["uri"]
        version = params.get("version")
        diags = list(params.get("diagnostics", []))
        is_inc = bool(params.get("isIncremental", False))
        prev = self.by_uri.get(uri)
        if prev is not None and is_inc and self.version_by_uri.get(uri) == version:
            prev.extend(diags)
        else:
            self.by_uri[uri] = diags
            self.version_by_uri[uri] = version

    def get(self, uri: str) -> list[dict[str, Any]]:
        return list(self.by_uri.get(uri, []))


@dataclass
class LspClient:
    cmd: list[str]
    cwd: Path
    env: dict[str, str] | None = None
    label: str = "server"
    timeout: float = 120.0
    proc: subprocess.Popen | None = field(default=None, init=False)
    _next_id: int = field(default=0, init=False)
    _lock: threading.Lock = field(default_factory=threading.Lock, init=False)
    _pending: dict[Any, queue.Queue] = field(default_factory=dict, init=False)
    _reader: threading.Thread | None = field(default=None, init=False)
    _stderr_thread: threading.Thread | None = field(default=None, init=False)
    stderr_lines: list[str] = field(default_factory=list, init=False)
    diagnostics: DiagnosticAccumulator = field(default_factory=DiagnosticAccumulator, init=False)
    diag_events: list[dict[str, Any]] = field(default_factory=list, init=False)
    progress_events: list[dict[str, Any]] = field(default_factory=list, init=False)
    server_requests: list[dict[str, Any]] = field(default_factory=list, init=False)
    other_notifications: list[dict[str, Any]] = field(default_factory=list, init=False)
    _eof: bool = field(default=False, init=False)

    def start(self) -> None:
        full_env = os.environ.copy()
        if self.env:
            full_env.update(self.env)
        self.proc = subprocess.Popen(
            self.cmd,
            cwd=str(self.cwd),
            env=full_env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self._reader = threading.Thread(target=self._read_loop, daemon=True)
        self._reader.start()
        self._stderr_thread = threading.Thread(target=self._stderr_loop, daemon=True)
        self._stderr_thread.start()

    def _stderr_loop(self) -> None:
        assert self.proc and self.proc.stderr
        for raw in self.proc.stderr:
            self.stderr_lines.append(raw.decode("utf-8", errors="replace").rstrip("\n"))

    def _send_raw(self, msg: dict[str, Any]) -> None:
        assert self.proc and self.proc.stdin
        data = lsp_encode(msg)
        with self._lock:
            self.proc.stdin.write(data)
            self.proc.stdin.flush()

    def _read_loop(self) -> None:
        assert self.proc and self.proc.stdout
        try:
            while True:
                msg = lsp_read_message(self.proc.stdout)
                if msg is None:
                    break
                if "id" in msg and "method" in msg:
                    # Server -> client request (e.g. client/registerCapability)
                    self.server_requests.append(msg)
                    self._send_raw({"jsonrpc": "2.0", "id": msg["id"], "result": None})
                elif "id" in msg:
                    with self._lock:
                        q = self._pending.pop(msg["id"], None)
                    if q is not None:
                        q.put(msg)
                elif "method" in msg:
                    method = msg["method"]
                    params = msg.get("params")
                    if method == "textDocument/publishDiagnostics" and isinstance(params, dict):
                        with self._lock:
                            self.diagnostics.apply(params)
                            self.diag_events.append(params)
                    elif method == "$/lean/fileProgress" and isinstance(params, dict):
                        with self._lock:
                            self.progress_events.append(params)
                    else:
                        with self._lock:
                            self.other_notifications.append(msg)
        finally:
            self._eof = True
            with self._lock:
                for q in self._pending.values():
                    q.put({"__eof__": True})
                self._pending.clear()

    def request_async(self, method: str, params: Any = None) -> tuple[int, queue.Queue]:
        with self._lock:
            req_id = self._next_id
            self._next_id += 1
            q: queue.Queue = queue.Queue()
            self._pending[req_id] = q
        msg: dict[str, Any] = {"jsonrpc": "2.0", "id": req_id, "method": method}
        if params is not None:
            msg["params"] = params
        self._send_raw(msg)
        return req_id, q

    def request_and_notify(
        self,
        method: str,
        params: Any,
        notify_method: str,
        notify_params_fn: Any,
    ) -> tuple[int, queue.Queue]:
        """Write a request and follow-up notification in one stdin write."""
        assert self.proc and self.proc.stdin
        with self._lock:
            req_id = self._next_id
            self._next_id += 1
            q: queue.Queue = queue.Queue()
            self._pending[req_id] = q
            req_msg: dict[str, Any] = {"jsonrpc": "2.0", "id": req_id, "method": method}
            if params is not None:
                req_msg["params"] = params
            notif_msg: dict[str, Any] = {
                "jsonrpc": "2.0",
                "method": notify_method,
                "params": notify_params_fn(req_id),
            }
            self.proc.stdin.write(lsp_encode(req_msg) + lsp_encode(notif_msg))
            self.proc.stdin.flush()
        return req_id, q

    def notify_request_notify(
        self,
        pre_method: str,
        pre_params: Any,
        method: str,
        params: Any,
        post_method: str,
        post_params_fn: Any,
    ) -> tuple[int, queue.Queue]:
        """Write a leading notification, request, and follow-up notification in one stdin write."""
        assert self.proc and self.proc.stdin
        with self._lock:
            req_id = self._next_id
            self._next_id += 1
            q: queue.Queue = queue.Queue()
            self._pending[req_id] = q
            pre_msg: dict[str, Any] = {"jsonrpc": "2.0", "method": pre_method, "params": pre_params}
            req_msg: dict[str, Any] = {"jsonrpc": "2.0", "id": req_id, "method": method}
            if params is not None:
                req_msg["params"] = params
            post_msg: dict[str, Any] = {
                "jsonrpc": "2.0",
                "method": post_method,
                "params": post_params_fn(req_id),
            }
            self.proc.stdin.write(lsp_encode(pre_msg) + lsp_encode(req_msg) + lsp_encode(post_msg))
            self.proc.stdin.flush()
        return req_id, q

    def await_response(self, method: str, req_id: int, q: queue.Queue, timeout: float | None = None) -> dict[str, Any]:
        try:
            resp = q.get(timeout=timeout or self.timeout)
        except queue.Empty as exc:
            stderr_tail = "\n".join(self.stderr_lines[-20:])
            raise TimeoutError(
                f"[{self.label}] timeout waiting for {method} (id={req_id})\nstderr:\n{stderr_tail}"
            ) from exc
        if resp.get("__eof__"):
            stderr_tail = "\n".join(self.stderr_lines[-20:])
            raise RuntimeError(
                f"[{self.label}] server closed stdout while waiting for {method}\nstderr:\n{stderr_tail}"
            )
        return resp

    def request(self, method: str, params: Any = None, timeout: float | None = None) -> dict[str, Any]:
        req_id, q = self.request_async(method, params)
        return self.await_response(method, req_id, q, timeout=timeout)

    def notify(self, method: str, params: Any = None) -> None:
        msg: dict[str, Any] = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        self._send_raw(msg)

    def initialize(self, root_uri: str | None = None) -> dict[str, Any]:
        params = {
            "processId": os.getpid(),
            "rootUri": root_uri or path_to_uri(self.cwd),
            "capabilities": VSCODE_CLIENT_CAPABILITIES,
            "initializationOptions": VSCODE_INIT_OPTIONS,
        }
        resp = self.request("initialize", params)
        if "error" in resp:
            raise RuntimeError(f"[{self.label}] initialize failed: {resp['error']}")
        self.notify("initialized", {})
        return resp["result"]

    def did_open(self, uri: str, text: str, version: int = 1, dependency_build_mode: str = "never") -> None:
        self.notify(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": uri,
                    "languageId": "lean4",
                    "version": version,
                    "text": text,
                },
                "dependencyBuildMode": dependency_build_mode,
            },
        )

    def did_change(self, uri: str, version: int, changes: list[dict[str, Any]]) -> None:
        self.notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": changes,
            },
        )

    def did_save(self, uri: str, text: str | None = None) -> None:
        params: dict[str, Any] = {"textDocument": {"uri": uri}}
        if text is not None:
            params["text"] = text
        self.notify("textDocument/didSave", params)

    def did_close(self, uri: str) -> None:
        self.notify("textDocument/didClose", {"textDocument": {"uri": uri}})

    def wait_for_diagnostics(self, uri: str, version: int, timeout: float | None = None) -> float:
        t0 = time.perf_counter()
        resp = self.request("textDocument/waitForDiagnostics", {"uri": uri, "version": version}, timeout=timeout)
        elapsed = time.perf_counter() - t0
        if "error" in resp:
            stderr_tail = "\n".join(self.stderr_lines[-40:])
            raise RuntimeError(
                f"[{self.label}] waitForDiagnostics failed: {resp['error']}\nstderr:\n{stderr_tail}"
            )
        return elapsed

    def shutdown_and_exit(self, check_post_shutdown: bool = False) -> int:
        resp = self.request("shutdown", None)
        if "error" in resp:
            raise RuntimeError(f"[{self.label}] shutdown failed: {resp['error']}")
        if check_post_shutdown:
            after = self.request("textDocument/documentColor", {"textDocument": {"uri": "file:///nonexistent.lean"}})
            err = after.get("error")
            if not err or err.get("code") != -32600:
                raise AssertionError(f"[{self.label}] expected -32600 after shutdown, got {after}")
        self.notify("exit", None)
        assert self.proc
        try:
            return self.proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()
            raise RuntimeError(f"[{self.label}] did not exit after exit notification")

    def close(self) -> None:
        if self.proc and self.proc.poll() is None:
            self.proc.kill()
            self.proc.wait()


def normalize_message(text: str, workspace_root: Path | None = None) -> str:
    s = text.strip()
    s = UNIQ_RE.sub(r"\1._", s)
    if workspace_root is not None:
        s = s.replace(str(workspace_root.resolve()), "<WS>")
    return s


def normalize_diagnostic(d: dict[str, Any], workspace_root: Path | None = None) -> dict[str, Any]:
    out: dict[str, Any] = {
        "range": d.get("range"),
        "severity": d.get("severity"),
        "message": normalize_message(d.get("message", ""), workspace_root),
    }
    if "fullRange" in d and d["fullRange"] is not None:
        out["fullRange"] = d["fullRange"]
    if d.get("isSilent"):
        out["isSilent"] = True
    if d.get("leanTags"):
        out["leanTags"] = sorted(d["leanTags"])
    return out


def normalize_diagnostics(diags: list[dict[str, Any]], workspace_root: Path | None = None) -> list[dict[str, Any]]:
    norm = [normalize_diagnostic(d, workspace_root) for d in diags]
    norm.sort(
        key=lambda d: (
            d["range"]["start"]["line"],
            d["range"]["start"]["character"],
            d["range"]["end"]["line"],
            d["range"]["end"]["character"],
            d.get("severity") or 0,
            d["message"],
        )
    )
    return norm


def check_progress_invariants(events: list[dict[str, Any]], uri: str, version: int, label: str) -> None:
    matching = [
        e for e in events
        if e.get("textDocument", {}).get("uri") == uri
        and e.get("textDocument", {}).get("version") == version
    ]
    if not matching:
        raise AssertionError(f"[{label}] no $/lean/fileProgress notifications for {uri} v{version}")
    for e in matching:
        for item in e.get("processing", []):
            r = item["range"]
            if (r["start"]["line"], r["start"]["character"]) > (r["end"]["line"], r["end"]["character"]):
                raise AssertionError(f"[{label}] inverted progress range: {item}")
            kind = item.get("kind", 1)
            if kind not in (1, 2):
                raise AssertionError(f"[{label}] invalid progress kind: {item}")
    if matching[-1].get("processing") != []:
        raise AssertionError(
            f"[{label}] final $/lean/fileProgress for v{version} is not empty: {matching[-1]}"
        )


def check_initialize_result(init: dict[str, Any], label: str) -> None:
    server_info = init.get("serverInfo") or {}
    version = server_info.get("version", "")
    parts = version.split(".")
    if len(parts) < 3 or not all(p.isdigit() for p in parts[:3]):
        raise AssertionError(f"[{label}] serverInfo.version is not semver: {server_info}")
    if (int(parts[0]), int(parts[1]), int(parts[2])) < (0, 2, 0):
        raise AssertionError(f"[{label}] serverInfo.version < 0.2.0: {version}")
    caps = init.get("capabilities") or {}
    sync = caps.get("textDocumentSync")
    if isinstance(sync, dict):
        if not sync.get("openClose") or sync.get("change") != 2:
            raise AssertionError(f"[{label}] unexpected textDocumentSync: {sync}")
    elif sync != 2:
        raise AssertionError(f"[{label}] expected incremental textDocumentSync (2), got {sync}")
    if "colorProvider" not in caps:
        raise AssertionError(f"[{label}] missing colorProvider in capabilities")


def check_toolchain_versions(toolchain_dir: Path) -> None:
    for bin_name, regex in [("lean", LEAN_VERSION_RE), ("lake", re.compile(r"Lake version"))]:
        exe = toolchain_dir / "bin" / bin_name
        res = subprocess.run([str(exe), "--version"], capture_output=True, text=True, timeout=15)
        if res.returncode != 0:
            raise AssertionError(f"{exe} --version failed ({res.returncode}): {res.stderr}")
        if not regex.search(res.stdout):
            raise AssertionError(f"{exe} --version output did not match {regex.pattern}: {res.stdout!r}")


def run_lifecycle_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    uri = path_to_uri(file_path)
    init = client.initialize()
    check_initialize_result(init, client.label)
    client.did_open(uri, "", version=1)
    t1 = client.wait_for_diagnostics(uri, 1)
    check_progress_invariants(client.progress_events, uri, 1, client.label)
    color = client.request("textDocument/documentColor", {"textDocument": {"uri": uri}})
    if color.get("result") != []:
        raise AssertionError(f"[{client.label}] documentColor expected [], got {color}")
    # Unknown method should return -32601 MethodNotFound
    unknown = client.request("$/leap/nonexistentMethod", {"textDocument": {"uri": uri}})
    if not unknown.get("error") or unknown["error"].get("code") != -32601:
        raise AssertionError(f"[{client.label}] expected -32601 for unknown method, got {unknown}")
    # Incremental change adding a comment line
    client.did_change(
        uri,
        2,
        [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}}, "text": "-- hello\n"}],
    )
    t2 = client.wait_for_diagnostics(uri, 2)
    check_progress_invariants(client.progress_events, uri, 2, client.label)
    client.did_save(uri, "-- hello\n")
    client.did_close(uri)
    code = client.shutdown_and_exit(check_post_shutdown=True)
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")
    return {
        "init_version": (init.get("serverInfo") or {}).get("version"),
        "v1_diags": normalize_diagnostics(client.diagnostics.get(uri)),
        "v1_ms": round(t1 * 1000, 1),
        "v2_ms": round(t2 * 1000, 1),
    }


def run_diagnostics_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    uri = path_to_uri(file_path)
    client.initialize()
    src_v1 = (
        "-- Unicode: α β → ∀ ℕ\n"
        "def ok (α : Type) (x : α) : α := x\n"
        "def bad : Nat := \"oops\"\n"
        "theorem warn_sorry : 1 = 1 := by sorry\n"
        "theorem unsolved : 1 = 1 := by\n"
        "theorem solved : 1 = 1 := by rfl\n"
        "#check ok\n"
    )
    client.did_open(uri, src_v1, version=1)
    t1 = client.wait_for_diagnostics(uri, 1)
    check_progress_invariants(client.progress_events, uri, 1, client.label)
    v1_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Incremental edit: fix `bad` on line 2 (`"oops"` -> `42`), leaving earlier & later lines intact.
    client.did_change(
        uri,
        2,
        [
            {
                "range": {"start": {"line": 2, "character": 17}, "end": {"line": 2, "character": 23}},
                "text": "42",
            }
        ],
    )
    t2 = client.wait_for_diagnostics(uri, 2)
    check_progress_invariants(client.progress_events, uri, 2, client.label)
    v2_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Incremental edit: introduce a parse error at end of file (must reuse all earlier commands).
    client.did_change(
        uri,
        3,
        [
            {
                "range": {"start": {"line": 7, "character": 0}, "end": {"line": 7, "character": 0}},
                "text": "def broken :=\n",
            }
        ],
    )
    t3 = client.wait_for_diagnostics(uri, 3)
    check_progress_invariants(client.progress_events, uri, 3, client.label)
    v3_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Header edit: add `import Std` at line 0 (triggers worker restart with new imports).
    client.did_change(
        uri,
        4,
        [
            {
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}},
                "text": "import Std\n",
            }
        ],
    )
    t4 = client.wait_for_diagnostics(uri, 4)
    check_progress_invariants(client.progress_events, uri, 4, client.label)
    v4_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    client.did_close(uri)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")
    return {
        "v1_diags": v1_diags,
        "v2_diags": v2_diags,
        "v3_diags": v3_diags,
        "v4_diags": v4_diags,
        "timings_ms": {
            "v1": round(t1 * 1000, 1),
            "v2": round(t2 * 1000, 1),
            "v3": round(t3 * 1000, 1),
            "v4": round(t4 * 1000, 1),
        },
    }


def run_workspace_edit_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    uri = path_to_uri(file_path)
    text = file_path.read_text(encoding="utf-8")
    if not text.endswith("\n"):
        text += "\n"
    lines = text.splitlines(keepends=True)
    end_line = len(lines)
    client.initialize()
    client.did_open(uri, text, version=1)
    t_open = client.wait_for_diagnostics(uri, 1)
    check_progress_invariants(client.progress_events, uri, 1, client.label)
    open_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Append a failing definition at the bottom of the file to measure incremental edit latency.
    snippet = "\nprivate def __leap_lsp_probe : Nat := \"err\"\n"
    client.did_change(
        uri,
        2,
        [{"range": {"start": {"line": end_line, "character": 0}, "end": {"line": end_line, "character": 0}}, "text": snippet}],
    )
    t_err = client.wait_for_diagnostics(uri, 2)
    check_progress_invariants(client.progress_events, uri, 2, client.label)
    err_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Fix the appended definition.
    fix_line = end_line + 1
    client.did_change(
        uri,
        3,
        [
            {
                "range": {"start": {"line": fix_line, "character": 38}, "end": {"line": fix_line, "character": 43}},
                "text": "0",
            }
        ],
    )
    t_fix = client.wait_for_diagnostics(uri, 3)
    check_progress_invariants(client.progress_events, uri, 3, client.label)
    fix_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    client.did_close(uri)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")
    return {
        "open_diags": open_diags,
        "err_diags": err_diags,
        "fix_diags": fix_diags,
        "timings_ms": {
            "open": round(t_open * 1000, 1),
            "edit_err": round(t_err * 1000, 1),
            "edit_fix": round(t_fix * 1000, 1),
        },
    }


def normalize_rpcrefs(val: Any) -> Any:
    """Alpha-rename opaque `{"__rpcref": "<decimal>"}` handles deterministically for diffing."""
    mapping: dict[str, str] = {}

    def walk(x: Any) -> Any:
        if isinstance(x, dict):
            if list(x.keys()) == ["__rpcref"] and isinstance(x["__rpcref"], str):
                ref = x["__rpcref"]
                if ref not in mapping:
                    mapping[ref] = f"ref#{len(mapping)}"
                return {"__rpcref": mapping[ref]}
            return {k: walk(v) for k, v in x.items()}
        if isinstance(x, list):
            return [walk(e) for e in x]
        if isinstance(x, str):
            return UNIQ_RE.sub(r"\1._", x)
        return x

    return walk(val)


def find_first_rpcref(val: Any) -> dict[str, str] | None:
    if isinstance(val, dict):
        if list(val.keys()) == ["__rpcref"] and isinstance(val["__rpcref"], str):
            return val
        for v in val.values():
            found = find_first_rpcref(v)
            if found is not None:
                return found
    elif isinstance(val, list):
        for e in val:
            found = find_first_rpcref(e)
            if found is not None:
                return found
    return None


def find_first_info_rpcref(val: Any) -> dict[str, str] | None:
    """Find the first `WithRpcRef InfoWithCtx` (`{"info": {"__rpcref": "..."}}`) inside a `CodeWithInfos`."""
    if isinstance(val, dict):
        info = val.get("info")
        if isinstance(info, dict) and list(info.keys()) == ["__rpcref"] and isinstance(info["__rpcref"], str):
            return info
        for v in val.values():
            found = find_first_info_rpcref(v)
            if found is not None:
                return found
    elif isinstance(val, list):
        for e in val:
            found = find_first_info_rpcref(e)
            if found is not None:
                return found
    return None


def find_first_lazy_trace_rpcref(val: Any) -> dict[str, str] | None:
    """Find the first `{"lazy": {"__rpcref": "..."}}` trace children ref inside an `InteractiveMessage`."""
    if isinstance(val, dict):
        lazy = val.get("lazy")
        if isinstance(lazy, dict) and list(lazy.keys()) == ["__rpcref"] and isinstance(lazy["__rpcref"], str):
            return lazy
        for v in val.values():
            found = find_first_lazy_trace_rpcref(v)
            if found is not None:
                return found
    elif isinstance(val, list):
        for e in val:
            found = find_first_lazy_trace_rpcref(e)
            if found is not None:
                return found
    return None


def _pos_le(a: dict[str, int], b: dict[str, int]) -> bool:
    return (a["line"], a["character"]) <= (b["line"], b["character"])


def normalize_locations(links: Any, workspace_root: Path) -> Any:
    if not isinstance(links, list):
        return links
    out = []
    ws_uri = path_to_uri(workspace_root)
    for link in links:
        if not isinstance(link, dict):
            out.append(link)
            continue
        item = dict(link)
        uri = item.get("targetUri", "")
        if isinstance(uri, str):
            if uri.startswith(ws_uri):
                item["targetUri"] = "<WS>" + uri[len(ws_uri):]
            elif "/src/lean/" in uri:
                item["targetUri"] = "<LEAN_SRC>/" + uri.split("/src/lean/", 1)[1]
        # Stock's Watchdog replaces `targetRange` with `.ilean`'s `targetSelectionRange`, whereas
        # FileWorker / leap return the full declaration range from `declRangeExt` as `targetRange`.
        # Verify `targetRange` encloses `targetSelectionRange`, then compare exact URI, origin, and selection.
        tr = item.get("targetRange")
        tsr = item.get("targetSelectionRange")
        if isinstance(tr, dict) and isinstance(tsr, dict):
            if not (_pos_le(tr["start"], tsr["start"]) and _pos_le(tsr["end"], tr["end"])):
                raise AssertionError(f"targetRange {tr} does not enclose targetSelectionRange {tsr}")
            item["targetRange"] = tsr
        out.append(item)
    return out


def run_interactive_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    init_res = client.initialize()
    caps = init_res.get("capabilities", {})
    for cap in ("hoverProvider", "definitionProvider", "declarationProvider", "typeDefinitionProvider"):
        if not caps.get(cap):
            raise AssertionError(f"[{client.label}] missing capability {cap}: {caps}")
    rpc_prov = caps.get("experimental", {}).get("rpcProvider")
    if not rpc_prov or rpc_prov.get("rpcWireFormat") != "v1":
        raise AssertionError(f"[{client.label}] unexpected rpcProvider: {rpc_prov}")

    uri = path_to_uri(file_path)
    src = (
        "import Std\n"
        "\n"
        "/-- Docstring for helper `addOne`. -/\n"
        "def addOne (n : Nat) : Nat := n + 1\n"
        "\n"
        "theorem addOne_eq (k : Nat) : addOne k = k + 1 := by\n"
        "  unfold addOne\n"
        "  rfl\n"
        "\n"
        "def useStd : Nat := Nat.add (addOne 2) 3\n"
        "\n"
        "#check addOne\n"
        "\n"
        "set_option trace.Meta.Tactic.simp true in\n"
        "theorem simp_trace (x : Nat) : x + 0 = x := by simp\n"
    )
    file_path.write_text(src, encoding="utf-8")
    client.did_open(uri, src, version=1)
    t_open = client.wait_for_diagnostics(uri, 1)

    def pos_params(line: int, ch: int) -> dict[str, Any]:
        return {"textDocument": {"uri": uri}, "position": {"line": line, "character": ch}}

    # 1. Hover: local var, documented def, tactic ref
    hover_local = client.request("textDocument/hover", pos_params(3, 30)).get("result")
    hover_def = client.request("textDocument/hover", pos_params(6, 10)).get("result")

    # 2. Go-to-definition / declaration / typeDefinition
    def_import = normalize_locations(
        client.request("textDocument/definition", pos_params(0, 8)).get("result"), file_path.parent
    )
    def_binder = normalize_locations(
        client.request("textDocument/definition", pos_params(3, 30)).get("result"), file_path.parent
    )
    def_local = normalize_locations(
        client.request("textDocument/definition", pos_params(6, 10)).get("result"), file_path.parent
    )
    def_core = normalize_locations(
        client.request("textDocument/definition", pos_params(9, 22)).get("result"), file_path.parent
    )
    typedef_addone = normalize_locations(
        client.request("textDocument/typeDefinition", pos_params(9, 30)).get("result"), file_path.parent
    )

    # 3. Plain goals & plain term goal
    plain_goal_before = client.request("$/lean/plainGoal", pos_params(6, 2)).get("result")
    plain_goal_after = client.request("$/lean/plainGoal", pos_params(6, 15)).get("result")
    plain_term_goal = client.request("$/lean/plainTermGoal", pos_params(3, 30)).get("result")

    # 4. RPC session: connect -> interactive goals, term goal, diagnostics, infoToInteractive, getGoToLocation -> keepAlive -> release
    conn = client.request("$/lean/rpc/connect", {"uri": uri})
    if "error" in conn or not isinstance(conn.get("result", {}).get("sessionId"), str):
        raise AssertionError(f"[{client.label}] rpc/connect failed: {conn}")
    sid = conn["result"]["sessionId"]

    def rpc_call(method: str, params: Any, line: int = 6, ch: int = 2, session_id: str = sid) -> dict[str, Any]:
        return client.request(
            "$/lean/rpc/call",
            {
                "textDocument": {"uri": uri},
                "position": {"line": line, "character": ch},
                "sessionId": session_id,
                "method": method,
                "params": params,
            },
        )

    igoals_before = rpc_call("Lean.Widget.getInteractiveGoals", pos_params(6, 2), 6, 2)
    igoals_after = rpc_call("Lean.Widget.getInteractiveGoals", pos_params(6, 15), 6, 15)
    iterm_goal = rpc_call("Lean.Widget.getInteractiveTermGoal", pos_params(3, 30), 3, 30)
    idiags = rpc_call("Lean.Widget.getInteractiveDiagnostics", {"lineRange": {"start": 10, "end": 12}}, 11, 0)

    # Exercise infoToInteractive + getGoToLocation on a live `InfoWithCtx` rpcref returned by getInteractiveGoals
    raw_ref = find_first_info_rpcref(igoals_before.get("result"))
    if raw_ref is None:
        raise AssertionError(f"[{client.label}] no InfoWithCtx rpcref in getInteractiveGoals: {igoals_before}")
    popup_resp = rpc_call("Lean.Widget.InteractiveDiagnostics.infoToInteractive", raw_ref, 6, 2)
    if "error" in popup_resp or popup_resp.get("result") is None:
        raise AssertionError(f"[{client.label}] infoToInteractive failed: {popup_resp}")
    popup_res = popup_resp.get("result")
    goto_resp = rpc_call("Lean.Widget.getGoToLocation", {"kind": "definition", "info": raw_ref}, 6, 2)
    if "error" in goto_resp:
        raise AssertionError(f"[{client.label}] getGoToLocation failed: {goto_resp}")
    goto_res = normalize_locations(goto_resp.get("result"), file_path.parent)
    client.notify("$/lean/rpc/release", {"uri": uri, "sessionId": sid, "refs": [raw_ref]})

    # Exercise highlightMatches on the `#check addOne` interactive diagnostic message
    idiags_res = idiags.get("result") or []
    if not idiags_res:
        raise AssertionError(f"[{client.label}] expected #check interactive diagnostic, got {idiags}")
    hl_resp = rpc_call(
        "Lean.Widget.highlightMatches",
        {"query": "addOne", "msg": idiags_res[0]["message"]},
        11,
        0,
    )
    if "error" in hl_resp or hl_resp.get("result") is None:
        raise AssertionError(f"[{client.label}] highlightMatches failed: {hl_resp}")

    # Exercise lazyTraceChildrenToInteractive on `simp_trace` (lines 13-14)
    trace_diags = rpc_call(
        "Lean.Widget.getInteractiveDiagnostics", {"lineRange": {"start": 13, "end": 15}}, 14, 0
    ).get("result")
    lazy_ref = find_first_lazy_trace_rpcref(trace_diags)
    lazy_children = None
    if lazy_ref is not None:
        lazy_resp = rpc_call("Lean.Widget.lazyTraceChildrenToInteractive", lazy_ref, 14, 0)
        if "error" in lazy_resp:
            raise AssertionError(f"[{client.label}] lazyTraceChildrenToInteractive failed: {lazy_resp}")
        lazy_children = lazy_resp.get("result")

    client.notify("$/lean/rpc/keepAlive", {"uri": uri, "sessionId": sid})

    # Verify invalid session returns -32900 (RpcNeedsReconnect)
    bad_sess = rpc_call("Lean.Widget.getInteractiveGoals", pos_params(6, 2), 6, 2, session_id="999999999")
    bad_code = bad_sess.get("error", {}).get("code")
    if bad_code != -32900:
        raise AssertionError(f"[{client.label}] expected -32900 for invalid RPC session, got {bad_sess}")

    # Incremental edit at EOF: append a new theorem, verify BOTH reused prefix AND new bottom theorem answer queries
    extra = "\ntheorem addOne_zero : addOne 0 = 1 := by\n  unfold addOne\n  rfl\n"
    client.did_change(
        uri,
        2,
        [{"range": {"start": {"line": 15, "character": 0}, "end": {"line": 15, "character": 0}}, "text": extra}],
    )
    t_v2 = client.wait_for_diagnostics(uri, 2)
    v2_prefix_hover = client.request("textDocument/hover", pos_params(6, 10)).get("result")
    v2_new_goal = client.request("$/lean/plainGoal", pos_params(17, 15)).get("result")

    client.did_close(uri)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")

    return {
        "open_ms": round(t_open * 1000, 1),
        "v2_ms": round(t_v2 * 1000, 1),
        "hover_local": hover_local,
        "hover_def": hover_def,
        "def_import": def_import,
        "def_binder": def_binder,
        "def_local": def_local,
        "def_core": def_core,
        "typedef_addone": typedef_addone,
        "plain_goal_before": plain_goal_before,
        "plain_goal_after": plain_goal_after,
        "plain_term_goal": plain_term_goal,
        "igoals_before": normalize_rpcrefs(igoals_before.get("result")),
        "igoals_after": normalize_rpcrefs(igoals_after.get("result")),
        "iterm_goal": normalize_rpcrefs(iterm_goal.get("result")),
        "idiags": normalize_rpcrefs(idiags_res),
        "highlight_matches": normalize_rpcrefs(hl_resp.get("result")),
        "lazy_trace_nonempty": bool(lazy_children),
        "popup": normalize_rpcrefs(popup_res),
        "rpc_goto": goto_res,
        "invalid_session_code": bad_code,
        "v2_prefix_hover": v2_prefix_hover,
        "v2_new_goal": v2_new_goal,
    }


def run_widgets_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    """M3 differential suite: OptionInfo hover, include_str, @[widget_module], #widget,
    show_panel_widgets (local + erase), getWidgets, getWidgetSource, custom @[server_rpc_method]
    (initial + edited body after didChange), and InteractiveDiagnostics.msgToInteractive."""
    js_path = file_path.parent / "widget.js"
    js_text = "export default function () { return 'leap-widget-ok'; }\n"
    js_path.write_text(js_text, encoding="utf-8")

    uri = path_to_uri(file_path)
    v1 = (
        "import Lean.Widget.UserWidget\n"               # 0
        "import Lean.Widget.Commands\n"                 # 1
        "import Lean.Widget.InteractiveDiagnostic\n"    # 2
        "set_option pp.all false\n"                     # 3
        "@[widget_module]\n"                            # 4
        "def myWidget : Lean.Widget.Module where\n"     # 5
        "  javascript := include_str \"widget.js\"\n"   # 6
        "#widget myWidget with Lean.Json.mkObj [(\"k\", 42)]\n"  # 7
        "show_panel_widgets [local myWidget]\n"         # 8
        "def afterShow : Nat := 1\n"                    # 9
        "show_panel_widgets [-myWidget]\n"              # 10
        "def afterHide : Nat := 2\n"                    # 11
        "@[server_rpc_method]\n"                        # 12
        "def myRpc (n : Nat) : Lean.Server.RequestM (Lean.Server.RequestTask Nat) :=\n"  # 13
        "  return .pure (n + 10)\n"                     # 14
        "@[server_rpc_method]\n"                        # 15
        "def mkMsgRef (_ : Unit) : Lean.Server.RequestM (Lean.Server.RequestTask (Lean.Server.WithRpcRef Lean.MessageData)) :=\n"  # 16
        "  return .pure (← Lean.Server.WithRpcRef.mk (.ofFormat (.text \"hello from rpc\")))\n"  # 17
    )
    client.initialize(uri)
    client.did_open(uri, v1, version=1)
    t_open = client.wait_for_diagnostics(uri, 1)

    def pos_params(line: int, ch: int) -> dict[str, Any]:
        return {"textDocument": {"uri": uri}, "position": {"line": line, "character": ch}}

    # 1. OptionInfo hover on `pp.all` (line 3, col 12)
    hover_option = client.request("textDocument/hover", pos_params(3, 12)).get("result")

    # 2. RPC connect
    conn = client.request("$/lean/rpc/connect", {"uri": uri})
    if "error" in conn or not isinstance(conn.get("result", {}).get("sessionId"), str):
        raise AssertionError(f"[{client.label}] rpc/connect failed: {conn}")
    sid = conn["result"]["sessionId"]

    def rpc_call(method: str, params: Any, line: int, ch: int) -> dict[str, Any]:
        return client.request(
            "$/lean/rpc/call",
            {
                "textDocument": {"uri": uri},
                "position": {"line": line, "character": ch},
                "sessionId": sid,
                "method": method,
                "params": params,
            },
        )

    # 3. getWidgets on `#widget` (line 7), `afterShow` (line 9), `afterHide` (line 11)
    w_cmd = rpc_call("Lean.Widget.getWidgets", {"line": 7, "character": 0}, 7, 0)
    if "error" in w_cmd:
        raise AssertionError(f"[{client.label}] getWidgets(line 7) failed: {w_cmd}")
    w_shown = rpc_call("Lean.Widget.getWidgets", {"line": 9, "character": 0}, 9, 0)
    if "error" in w_shown:
        raise AssertionError(f"[{client.label}] getWidgets(line 9) failed: {w_shown}")
    w_hidden = rpc_call("Lean.Widget.getWidgets", {"line": 11, "character": 0}, 11, 0)
    if "error" in w_hidden:
        raise AssertionError(f"[{client.label}] getWidgets(line 11) failed: {w_hidden}")

    # 4. getWidgetSource using the javascriptHash from getWidgets
    widgets_list = (w_cmd.get("result") or {}).get("widgets") or []
    if not widgets_list:
        raise AssertionError(f"[{client.label}] expected widget on line 7, got {w_cmd}")
    js_hash = widgets_list[0]["javascriptHash"]
    w_src = rpc_call(
        "Lean.Widget.getWidgetSource",
        {"hash": js_hash, "pos": {"line": 7, "character": 0}},
        7,
        0,
    )
    if "error" in w_src:
        raise AssertionError(f"[{client.label}] getWidgetSource failed: {w_src}")

    # 5. Custom @[server_rpc_method] initial call
    rpc_v1 = rpc_call("myRpc", 5, 14, 0)
    if "error" in rpc_v1:
        raise AssertionError(f"[{client.label}] myRpc v1 failed: {rpc_v1}")

    # 6. msgToInteractive via custom RPC returning WithRpcRef MessageData
    msg_ref_resp = rpc_call("mkMsgRef", {}, 17, 0)
    if "error" in msg_ref_resp:
        raise AssertionError(f"[{client.label}] mkMsgRef failed: {msg_ref_resp}")
    msg_interactive = rpc_call(
        "Lean.Widget.InteractiveDiagnostics.msgToInteractive",
        {"msg": msg_ref_resp["result"], "indent": 0},
        17,
        0,
    )
    if "error" in msg_interactive:
        raise AssertionError(f"[{client.label}] msgToInteractive failed: {msg_interactive}")

    # 7. Edit custom @[server_rpc_method] body in-place (`n + 10` -> `n + 100`) and call again!
    client.did_change(
        uri,
        2,
        [{"range": {"start": {"line": 14, "character": 0}, "end": {"line": 15, "character": 0}},
          "text": "  return .pure (n + 100)\n"}],
    )
    t_v2 = client.wait_for_diagnostics(uri, 2)
    rpc_v2 = rpc_call("myRpc", 5, 14, 0)
    if "error" in rpc_v2:
        raise AssertionError(f"[{client.label}] myRpc v2 failed: {rpc_v2}")

    client.did_close(uri)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")

    return {
        "open_ms": round(t_open * 1000, 1),
        "v2_ms": round(t_v2 * 1000, 1),
        "hover_option": hover_option,
        "widgets_cmd": normalize_rpcrefs(w_cmd.get("result")),
        "widgets_shown": normalize_rpcrefs(w_shown.get("result")),
        "widgets_hidden": normalize_rpcrefs(w_hidden.get("result")),
        "widget_source": w_src.get("result"),
        "rpc_v1": rpc_v1.get("result"),
        "rpc_v2": rpc_v2.get("result"),
        "msg_interactive": normalize_rpcrefs(msg_interactive.get("result")),
    }


def wait_for_diag_predicate(
    client: LspClient, uri: str, pred: Any, timeout: float = 15.0
) -> list[dict[str, Any]]:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        with client._lock:
            cur = list(client.diagnostics.by_uri.get(uri, []))
        if pred(cur):
            return cur
        time.sleep(0.05)
    with client._lock:
        cur = list(client.diagnostics.by_uri.get(uri, []))
    raise TimeoutError(f"[{client.label}] timed out waiting for diagnostic condition on {uri}; last={cur}")


def run_stale_dep_session(client: LspClient, ws_dir: Path) -> dict[str, Any]:
    """M3 differential suite: workspace dependency build on didOpen(once), watched-file stale-dep
    sticky diagnostic (LSP + getInteractiveDiagnostics), sticky persistence across didChange,
    Restart File (didClose + didOpen(once)) incremental dependency rebuild, and didSave stale-dep."""
    lib_a = ws_dir / "M3Ws" / "LibA.lean"
    lib_b = ws_dir / "M3Ws" / "LibB.lean"
    uri_a = path_to_uri(lib_a)
    uri_b = path_to_uri(lib_b)
    text_b_v1 = "import M3Ws.LibA\ndef check : Nat := secret\n#check secret\n"
    text_b_v2 = text_b_v1 + "-- edited\n"

    # Reset LibA to v1 before starting this server's session
    lib_a.write_text("def secret : Nat := 10\n", encoding="utf-8")
    lib_b.write_text(text_b_v1, encoding="utf-8")

    client.initialize(path_to_uri(ws_dir))
    client.did_open(uri_b, text_b_v1, version=1, dependency_build_mode="once")
    t_open = client.wait_for_diagnostics(uri_b, 1)
    v1_diags = normalize_diagnostics(client.diagnostics.by_uri.get(uri_b, []), ws_dir)
    # Give stock's async `$/lean/importClosure` worker->watchdog notification a brief moment to land.
    time.sleep(0.5)

    # Modify LibA on disk and notify watched-file change -> sticky diagnostic must appear on LibB
    lib_a.write_text("def secret : String := \"updated\"\n", encoding="utf-8")
    client.notify("workspace/didChangeWatchedFiles", {"changes": [{"uri": uri_a, "type": 2}]})
    has_stale = lambda ds: any("Restart File" in (d.get("message") or "") for d in ds)
    stale_raw = wait_for_diag_predicate(client, uri_b, has_stale, timeout=15.0)
    stale_diags = normalize_diagnostics(stale_raw, ws_dir)

    # Verify sticky diagnostic also appears in getInteractiveDiagnostics
    conn = client.request("$/lean/rpc/connect", {"uri": uri_b})
    if "error" in conn or not isinstance(conn.get("result", {}).get("sessionId"), str):
        raise AssertionError(f"[{client.label}] rpc/connect failed: {conn}")
    sid = conn["result"]["sessionId"]
    idiags_stale = client.request(
        "$/lean/rpc/call",
        {
            "textDocument": {"uri": uri_b},
            "position": {"line": 0, "character": 0},
            "sessionId": sid,
            "method": "Lean.Widget.getInteractiveDiagnostics",
            "params": {},
        },
    )
    if "error" in idiags_stale:
        raise AssertionError(f"[{client.label}] getInteractiveDiagnostics failed: {idiags_stale}")
    idiags_has_stale = any(
        "Restart File" in json.dumps(d.get("message"))
        for d in (idiags_stale.get("result") or [])
    )

    # Edit LibB: sticky diagnostic must persist across didChange
    client.did_change(
        uri_b,
        2,
        [{"range": {"start": {"line": 3, "character": 0}, "end": {"line": 3, "character": 0}}, "text": "-- edited\n"}],
    )
    client.wait_for_diagnostics(uri_b, 2)
    after_edit_diags = normalize_diagnostics(client.diagnostics.by_uri.get(uri_b, []), ws_dir)

    # Restart File (didClose + didOpen with dependencyBuildMode="once") -> rebuilds LibA, clears sticky, new type error!
    client.did_close(uri_b)
    client.did_open(uri_b, text_b_v2, version=1, dependency_build_mode="once")
    t_restart = client.wait_for_diagnostics(uri_b, 1)
    restarted_diags = normalize_diagnostics(client.diagnostics.by_uri.get(uri_b, []), ws_dir)
    # Give stock's async `$/lean/importClosure` notification a brief moment to land after restart.
    time.sleep(0.5)

    # Now trigger stale-dep via didSave on LibA
    lib_a.write_text("def secret : Nat := 99\n", encoding="utf-8")
    client.did_save(uri_a)
    didsave_raw = wait_for_diag_predicate(client, uri_b, has_stale, timeout=15.0)
    didsave_has_stale = has_stale(didsave_raw)

    client.did_close(uri_b)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")

    return {
        "open_ms": round(t_open * 1000, 1),
        "restart_ms": round(t_restart * 1000, 1),
        "v1_diags": v1_diags,
        "stale_diags": stale_diags,
        "idiags_has_stale": idiags_has_stale,
        "after_edit_diags": after_edit_diags,
        "restarted_diags": restarted_diags,
        "didsave_has_stale": didsave_has_stale,
    }


def run_restart_session(cmd: list[str], ws_dir: Path, label: str, timeout: float) -> dict[str, Any]:
    """Differential suite for server restart, Restart File (both orders), in-flight & closed-file
    error codes, old-session RPC calls, immediate Restart File progress/diagnostic clearing,
    and clean stderr."""
    dep_path = ws_dir / "RestartWs" / "Dep.lean"
    main_path = ws_dir / "RestartWs" / "Main.lean"
    lakefile = ws_dir / "lakefile.toml"
    uri_dep = path_to_uri(dep_path)
    uri_main = path_to_uri(main_path)
    main_text = "import RestartWs.Dep\n\ntheorem checkAnswer : answer = 42 := by\n  rfl\n"

    # Reset workspace state before running this server.
    lakefile.write_text(
        'name = "RestartWs"\ndefaultTargets = ["RestartWs"]\n\n[[lean_lib]]\nname = "RestartWs"\n',
        encoding="utf-8",
    )
    dep_path.write_text("def answer : Nat := 42\n", encoding="utf-8")
    main_path.write_text(main_text, encoding="utf-8")

    def start_client() -> LspClient:
        c = LspClient(cmd=cmd, cwd=ws_dir, label=label, timeout=timeout)
        c.start()
        c.initialize(path_to_uri(ws_dir))
        return c

    def rpc_connect(c: LspClient) -> str:
        resp = c.request("$/lean/rpc/connect", {"uri": uri_main})
        if "error" in resp or not isinstance(resp.get("result", {}).get("sessionId"), str):
            raise AssertionError(f"[{label}] rpc/connect failed: {resp}")
        return resp["result"]["sessionId"]

    def rpc_goals(c: LspClient, sid: str) -> dict[str, Any]:
        return c.request(
            "$/lean/rpc/call",
            {
                "textDocument": {"uri": uri_main},
                "position": {"line": 3, "character": 2},
                "sessionId": sid,
                "method": "Lean.Widget.getInteractiveGoals",
                "params": {
                    "textDocument": {"uri": uri_main},
                    "position": {"line": 3, "character": 2},
                },
            },
        )

    def goals_ok(resp: dict[str, Any]) -> bool:
        return "error" not in resp and isinstance((resp.get("result") or {}).get("goals"), list) and len(resp["result"]["goals"]) > 0

    all_stderr: list[str] = []

    # 1. Initial server session
    c1 = start_client()
    try:
        c1.did_open(uri_main, main_text, version=1, dependency_build_mode="once")
        c1.wait_for_diagnostics(uri_main, 1)
        sid1 = rpc_connect(c1)
        init_goals_ok = goals_ok(rpc_goals(c1, sid1))
        c1.did_close(uri_main)
        if c1.shutdown_and_exit() != 0:
            raise AssertionError(f"[{label}] server 1 non-zero exit")
    finally:
        c1.close()
        all_stderr.extend(c1.stderr_lines)

    # 2. Order A: Lakefile change -> Server Restart -> Restart File (with stale dep + in-flight + closed-file + old-session RPC)
    lakefile.write_text(lakefile.read_text(encoding="utf-8") + "\n# touched\n", encoding="utf-8")
    c2 = start_client()
    try:
        c2.did_open(uri_main, main_text, version=1, dependency_build_mode="once")
        c2.wait_for_diagnostics(uri_main, 1)
        # Calling RPC with old server's session ID must return RpcNeedsReconnect (-32900)
        old_after_server_restart = rpc_goals(c2, sid1).get("error", {}).get("code")
        sid2 = rpc_connect(c2)
        sid_changed_server_restart = sid2 != sid1
        after_server_restart_ok = goals_ok(rpc_goals(c2, sid2))
        time.sleep(0.5)

        # Modify Dep.lean and trigger stale-dependency diagnostic
        dep_path.write_text("def answer : Nat := 42\n-- changed for rebuild\n", encoding="utf-8")
        c2.notify("workspace/didChangeWatchedFiles", {"changes": [{"uri": uri_dep, "type": 2}]})
        has_stale = lambda ds: any("Restart File" in (d.get("message") or "") for d in ds)
        wait_for_diag_predicate(c2, uri_main, has_stale, timeout=15.0)

        # Start an in-flight request that will be pending when didClose arrives (exact infoview race)
        with c2._lock:
            prog_mark = len(c2.progress_events)
            diag_mark = len(c2.diag_events)
        inflight_id, inflight_q = c2.request_async(
            "textDocument/waitForDiagnostics", {"uri": uri_main, "version": 9999}
        )
        time.sleep(0.05)

        # Restart File step 1: didClose -> in-flight request must fail with ContentModified (-32801)
        c2.did_close(uri_main)
        inflight_resp = c2.await_response("textDocument/waitForDiagnostics", inflight_id, inflight_q)
        inflight_code = inflight_resp.get("error", {}).get("code")

        # Request arriving while file is closed (between didClose and didOpen) must return ContentModified (-32801)
        closed_file_code = rpc_goals(c2, sid2).get("error", {}).get("code")

        # Restart File step 2: didOpen with dependencyBuildMode="once"
        c2.did_open(uri_main, main_text, version=1, dependency_build_mode="once")
        c2.wait_for_diagnostics(uri_main, 1)

        with c2._lock:
            restart_progs = [e for e in c2.progress_events[prog_mark:] if e.get("textDocument", {}).get("uri") == uri_main]
            restart_diags = [e for e in c2.diag_events[diag_mark:] if e.get("uri") == uri_main]

        saw_cleared_stale = any(len(e.get("diagnostics", [])) == 0 for e in restart_diags)
        saw_processing_before_done = (
            len(restart_progs) >= 2
            and any(len(e.get("processing", [])) > 0 for e in restart_progs[:-1])
            and len(restart_progs[-1].get("processing", [])) == 0
        )

        # Old RPC session ID from before Restart File must return RpcNeedsReconnect (-32900)
        old_after_restart_file = rpc_goals(c2, sid2).get("error", {}).get("code")
        sid3 = rpc_connect(c2)
        sid_changed_restart_file = sid3 != sid2
        after_restart_file_ok = goals_ok(rpc_goals(c2, sid3))

        # 3. Order B (reverse): Restart File first, then Server Restart
        c2.did_close(uri_main)
        c2.did_open(uri_main, main_text, version=1, dependency_build_mode="once")
        c2.wait_for_diagnostics(uri_main, 1)
        sid4 = rpc_connect(c2)
        rev_restart_file_ok = goals_ok(rpc_goals(c2, sid4))
        c2.did_close(uri_main)
        if c2.shutdown_and_exit() != 0:
            raise AssertionError(f"[{label}] server 2 non-zero exit")
    finally:
        c2.close()
        all_stderr.extend(c2.stderr_lines)

    c3 = start_client()
    try:
        c3.did_open(uri_main, main_text, version=1, dependency_build_mode="once")
        c3.wait_for_diagnostics(uri_main, 1)
        old_after_rev_server = rpc_goals(c3, sid4).get("error", {}).get("code")
        sid5 = rpc_connect(c3)
        rev_server_restart_ok = goals_ok(rpc_goals(c3, sid5))
        c3.did_close(uri_main)
        if c3.shutdown_and_exit() != 0:
            raise AssertionError(f"[{label}] server 3 non-zero exit")
    finally:
        c3.close()
        all_stderr.extend(c3.stderr_lines)

    return {
        "init_goals_ok": init_goals_ok,
        "old_after_server_restart": old_after_server_restart,
        "sid_changed_server_restart": sid_changed_server_restart,
        "after_server_restart_ok": after_server_restart_ok,
        "inflight_code": inflight_code,
        "closed_file_code": closed_file_code,
        "saw_cleared_stale": saw_cleared_stale,
        "saw_processing_before_done": saw_processing_before_done,
        "old_after_restart_file": old_after_restart_file,
        "sid_changed_restart_file": sid_changed_restart_file,
        "after_restart_file_ok": after_restart_file_ok,
        "rev_restart_file_ok": rev_restart_file_ok,
        "old_after_rev_server": old_after_rev_server,
        "rev_server_restart_ok": rev_server_restart_ok,
        "stderr_lines": all_stderr,
    }


def run_features_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    """Post-M3 differential suite: completion + completionItem/resolve + import completion,
    documentHighlight, documentSymbol, foldingRange, signatureHelp, semanticTokens (full & range),
    inlayHint, and codeAction + codeAction/resolve."""
    uri = path_to_uri(file_path)
    src = (
        "import Std\n"                                   # 0
        "\n"                                             # 1
        "namespace Demo\n"                               # 2
        "/-- Adds two nats. -/\n"                        # 3
        "def addTwo (x y : Nat) : Nat :=\n"              # 4
        "  x + y + x\n"                                  # 5
        "\n"                                             # 6
        "def useAdd (n : Nat) : Nat :=\n"                # 7
        "  addTwo n 1\n"                                 # 8
        "\n"                                             # 9
        "theorem todo : True := by\n"                    # 10
        "  sorry\n"                                      # 11
        "\n"                                             # 12
        "def dotComplete (n : Nat) : Nat := n.su\n"      # 13
        "def sigTest : Nat := Nat.add 1 \n"              # 14
        "end Demo\n"                                     # 15
    )
    init = client.initialize(uri)
    caps = init.get("capabilities") or {}
    for cap in (
        "completionProvider",
        "documentHighlightProvider",
        "documentSymbolProvider",
        "foldingRangeProvider",
        "semanticTokensProvider",
        "codeActionProvider",
        "inlayHintProvider",
        "signatureHelpProvider",
    ):
        if not caps.get(cap):
            raise AssertionError(f"[{client.label}] missing capability {cap}: {caps}")

    client.did_open(uri, src, version=1)
    t_open = client.wait_for_diagnostics(uri, 1)

    def pos_params(line: int, ch: int) -> dict[str, Any]:
        return {"textDocument": {"uri": uri}, "position": {"line": line, "character": ch}}

    # 1. Completion (dot completion on `n.su`) + completionItem/resolve on `succ`
    comp_resp = client.request("textDocument/completion", pos_params(13, 39))
    if "error" in comp_resp:
        raise AssertionError(f"[{client.label}] completion failed: {comp_resp}")
    comp_items = (comp_resp.get("result") or {}).get("items") or []
    comp_labels = sorted(it.get("label") for it in comp_items if isinstance(it, dict))
    succ_item = next((it for it in comp_items if isinstance(it, dict) and it.get("label") == "succ"), None)
    if succ_item is None:
        raise AssertionError(f"[{client.label}] expected 'succ' in dot completions, got {comp_labels[:20]}")
    resolved = client.request("completionItem/resolve", succ_item)
    if "error" in resolved:
        raise AssertionError(f"[{client.label}] completionItem/resolve failed: {resolved}")
    resolved_detail = (resolved.get("result") or {}).get("detail")

    # 2. Import completion on `import Std` (line 0, col 10)
    imp_comp = client.request("textDocument/completion", pos_params(0, 10))
    if "error" in imp_comp:
        raise AssertionError(f"[{client.label}] import completion failed: {imp_comp}")
    imp_items = (imp_comp.get("result") or {}).get("items") or []
    imp_has_std = any(isinstance(it, dict) and it.get("label") == "Std" for it in imp_items)

    # 3. DocumentHighlight on `x` (line 5, col 2) and `addTwo` (line 8, col 3)
    hl_var = client.request("textDocument/documentHighlight", pos_params(5, 2)).get("result")
    hl_def = client.request("textDocument/documentHighlight", pos_params(8, 3)).get("result")

    # 4. DocumentSymbol
    doc_sym = client.request("textDocument/documentSymbol", {"textDocument": {"uri": uri}}).get("result")

    # 5. FoldingRange
    folding = client.request("textDocument/foldingRange", {"textDocument": {"uri": uri}}).get("result")

    # 6. SignatureHelp on `Nat.add 1 ` (line 14, col 31)
    sig_help = client.request("textDocument/signatureHelp", pos_params(14, 31)).get("result")

    # 7. SemanticTokens full & range
    sem_full = client.request("textDocument/semanticTokens/full", {"textDocument": {"uri": uri}}).get("result")
    sem_range = client.request(
        "textDocument/semanticTokens/range",
        {
            "textDocument": {"uri": uri},
            "range": {"start": {"line": 10, "character": 0}, "end": {"line": 12, "character": 0}},
        },
    ).get("result")

    # 8. InlayHint
    inlay = client.request(
        "textDocument/inlayHint",
        {
            "textDocument": {"uri": uri},
            "range": {"start": {"line": 0, "character": 0}, "end": {"line": 15, "character": 0}},
        },
    )
    if "error" in inlay:
        raise AssertionError(f"[{client.label}] inlayHint failed: {inlay}")

    # 9. CodeAction (on `sorry` line 11)
    ca_resp = client.request(
        "textDocument/codeAction",
        {
            "textDocument": {"uri": uri},
            "range": {"start": {"line": 11, "character": 2}, "end": {"line": 11, "character": 7}},
            "context": {"diagnostics": []},
        },
    )
    if "error" in ca_resp:
        raise AssertionError(f"[{client.label}] codeAction failed: {ca_resp}")

    client.did_close(uri)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")

    return {
        "open_ms": round(t_open * 1000, 1),
        "comp_labels": comp_labels,
        "resolved_detail": resolved_detail,
        "imp_has_std": imp_has_std,
        "hl_var": hl_var,
        "hl_def": hl_def,
        "doc_sym": doc_sym,
        "folding": folding,
        "sig_help": sig_help,
        "sem_full": sem_full,
        "sem_range": sem_range,
        "inlay": inlay.get("result"),
        "code_actions": ca_resp.get("result"),
    }


def _norm_ws_uri(uri: str, ws: Path) -> str:
    ws_uri = path_to_uri(ws)
    if uri.startswith(ws_uri):
        return "<WS>" + uri[len(ws_uri):]
    if "/src/lean/" in uri:
        return "<LEAN_SRC>/" + uri.split("/src/lean/", 1)[1]
    return uri


def _norm_refs_obj(val: Any, ws: Path) -> Any:
    if isinstance(val, dict):
        out = {}
        for k, v in val.items():
            nk = _norm_ws_uri(k, ws) if isinstance(k, str) and k.startswith("file://") else k
            if k == "uri" and isinstance(v, str):
                out[nk] = _norm_ws_uri(v, ws)
            else:
                out[nk] = _norm_refs_obj(v, ws)
        return out
    if isinstance(val, list):
        return [_norm_refs_obj(x, ws) for x in val]
    return val


def _sort_locations(locs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return sorted(
        locs,
        key=lambda x: (
            x["uri"],
            x["range"]["start"]["line"],
            x["range"]["start"]["character"],
            x["range"]["end"]["line"],
            x["range"]["end"]["character"],
        ),
    )


def run_refs_session(client: LspClient, ws: Path) -> dict[str, Any]:
    init_res = client.initialize(root_uri=path_to_uri(ws))
    caps = init_res.get("capabilities", {})
    for cap in ("referencesProvider", "callHierarchyProvider", "workspaceSymbolProvider"):
        if not caps.get(cap):
            raise AssertionError(f"[{client.label}] missing capability {cap}: {caps}")
    if not caps.get("renameProvider", {}).get("prepareProvider"):
        raise AssertionError(f"[{client.label}] missing renameProvider.prepareProvider: {caps}")
    if caps.get("experimental", {}).get("moduleHierarchyProvider") is None:
        raise AssertionError(f"[{client.label}] missing experimental.moduleHierarchyProvider: {caps}")

    lib_a = ws / "RefsWs" / "LibA.lean"
    lib_b = ws / "RefsWs" / "LibB.lean"
    root_f = ws / "RefsWs.lean"
    uri_a = path_to_uri(lib_a)
    uri_b = path_to_uri(lib_b)
    uri_r = path_to_uri(root_f)

    # Open LibA, LibB, and RefsWs with dependencyBuildMode="once" so imports are built cleanly.
    client.did_open(uri_a, lib_a.read_text(encoding="utf-8"), version=1, dependency_build_mode="once")
    client.wait_for_diagnostics(uri_a, 1)
    w_a = client.request("$/lean/waitForILeans", {"uri": uri_a, "version": 1})
    if "error" in w_a:
        raise AssertionError(f"[{client.label}] waitForILeans LibA failed: {w_a}")

    client.did_open(uri_b, lib_b.read_text(encoding="utf-8"), version=1, dependency_build_mode="once")
    client.wait_for_diagnostics(uri_b, 1)
    w_b = client.request("$/lean/waitForILeans", {"uri": uri_b, "version": 1})
    if "error" in w_b:
        raise AssertionError(f"[{client.label}] waitForILeans LibB failed: {w_b}")

    client.did_open(uri_r, root_f.read_text(encoding="utf-8"), version=1, dependency_build_mode="once")
    client.wait_for_diagnostics(uri_r, 1)
    w_r = client.request("$/lean/waitForILeans", {"uri": uri_r, "version": 1})
    if "error" in w_r:
        raise AssertionError(f"[{client.label}] waitForILeans RefsWs failed: {w_r}")

    # 1. References: local fvar `x` in LibA (line 2, col 12), cross-file `helper` (LibA line 2 col 5 & LibB line 2 col 32)
    refs_local_inc = _sort_locations(
        _norm_refs_obj(
            client.request(
                "textDocument/references",
                {
                    "textDocument": {"uri": uri_a},
                    "position": {"line": 2, "character": 12},
                    "context": {"includeDeclaration": True},
                },
            ).get("result", []),
            ws,
        )
    )
    refs_local_noinc = _sort_locations(
        _norm_refs_obj(
            client.request(
                "textDocument/references",
                {
                    "textDocument": {"uri": uri_a},
                    "position": {"line": 2, "character": 12},
                    "context": {"includeDeclaration": False},
                },
            ).get("result", []),
            ws,
        )
    )
    refs_helper_inc = _sort_locations(
        _norm_refs_obj(
            client.request(
                "textDocument/references",
                {
                    "textDocument": {"uri": uri_b},
                    "position": {"line": 2, "character": 32},
                    "context": {"includeDeclaration": True},
                },
            ).get("result", []),
            ws,
        )
    )
    refs_helper_noinc = _sort_locations(
        _norm_refs_obj(
            client.request(
                "textDocument/references",
                {
                    "textDocument": {"uri": uri_a},
                    "position": {"line": 2, "character": 5},
                    "context": {"includeDeclaration": False},
                },
            ).get("result", []),
            ws,
        )
    )

    # 2. prepareRename & rename (cross-file + local + invalid name error)
    prep_rename = client.request(
        "textDocument/prepareRename",
        {"textDocument": {"uri": uri_b}, "position": {"line": 2, "character": 32}},
    ).get("result")
    rename_cross = _norm_refs_obj(
        client.request(
            "textDocument/rename",
            {"textDocument": {"uri": uri_b}, "position": {"line": 2, "character": 32}, "newName": "helperNew"},
        ).get("result"),
        ws,
    )
    rename_local = _norm_refs_obj(
        client.request(
            "textDocument/rename",
            {"textDocument": {"uri": uri_b}, "position": {"line": 2, "character": 12}, "newName": "arg"},
        ).get("result"),
        ws,
    )
    rename_bad = client.request(
        "textDocument/rename",
        {"textDocument": {"uri": uri_b}, "position": {"line": 2, "character": 32}, "newName": "bad name"},
    )
    rename_bad_is_err = "error" in rename_bad

    # 3. CallHierarchy: prepare on `helper` & `caller`, incoming on `helper` & `caller`, outgoing on `caller`
    ch_helper_raw = client.request(
        "textDocument/prepareCallHierarchy",
        {"textDocument": {"uri": uri_a}, "position": {"line": 2, "character": 5}},
    ).get("result", [])
    ch_caller_raw = client.request(
        "textDocument/prepareCallHierarchy",
        {"textDocument": {"uri": uri_b}, "position": {"line": 2, "character": 5}},
    ).get("result", [])
    ch_helper_in = (
        client.request("callHierarchy/incomingCalls", {"item": ch_helper_raw[0]}).get("result", [])
        if ch_helper_raw
        else []
    )
    ch_caller_in = (
        client.request("callHierarchy/incomingCalls", {"item": ch_caller_raw[0]}).get("result", [])
        if ch_caller_raw
        else []
    )
    ch_caller_out = (
        client.request("callHierarchy/outgoingCalls", {"item": ch_caller_raw[0]}).get("result", [])
        if ch_caller_raw
        else []
    )

    # 4. ModuleHierarchy: prepare, imports, importedBy
    mh_lib_b = client.request("$/lean/prepareModuleHierarchy", {"textDocument": {"uri": uri_b}}).get("result")
    mh_lib_a = client.request("$/lean/prepareModuleHierarchy", {"textDocument": {"uri": uri_a}}).get("result")
    mh_b_imports = (
        client.request("$/lean/moduleHierarchy/imports", {"module": mh_lib_b}).get("result", [])
        if mh_lib_b
        else []
    )
    mh_a_imports = (
        client.request("$/lean/moduleHierarchy/imports", {"module": mh_lib_a}).get("result", [])
        if mh_lib_a
        else []
    )
    mh_a_imported_by = (
        client.request("$/lean/moduleHierarchy/importedBy", {"module": mh_lib_a}).get("result", [])
        if mh_lib_a
        else []
    )

    # 5. workspace/symbol
    ws_empty = client.request("workspace/symbol", {"query": ""}).get("result", [])
    ws_helper = [
        s
        for s in _norm_refs_obj(client.request("workspace/symbol", {"query": "helper"}).get("result", []), ws)
        if s["location"]["uri"].startswith("<WS>")
    ]
    ws_top = [
        s
        for s in _norm_refs_obj(client.request("workspace/symbol", {"query": "topCal"}).get("result", []), ws)
        if s["location"]["uri"].startswith("<WS>")
    ]

    client.did_close(uri_r)
    client.did_close(uri_b)
    client.did_close(uri_a)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")

    return {
        "refs_local_inc": refs_local_inc,
        "refs_local_noinc": refs_local_noinc,
        "refs_helper_inc": refs_helper_inc,
        "refs_helper_noinc": refs_helper_noinc,
        "prep_rename": prep_rename,
        "rename_cross": rename_cross,
        "rename_local": rename_local,
        "rename_bad_is_err": rename_bad_is_err,
        "ch_helper": _norm_refs_obj(ch_helper_raw, ws),
        "ch_helper_in": _norm_refs_obj(ch_helper_in, ws),
        "ch_caller": _norm_refs_obj(ch_caller_raw, ws),
        "ch_caller_in": _norm_refs_obj(ch_caller_in, ws),
        "ch_caller_out": [
            c for c in _norm_refs_obj(ch_caller_out, ws) if c["to"]["uri"].startswith("<WS>")
        ],
        "mh_lib_b": _norm_refs_obj(mh_lib_b, ws),
        "mh_b_imports": _norm_refs_obj(mh_b_imports, ws),
        "mh_a_imports": _norm_refs_obj(mh_a_imports, ws),
        "mh_a_imported_by": _norm_refs_obj(mh_a_imported_by, ws),
        "ws_empty": ws_empty,
        "ws_helper": ws_helper,
        "ws_top": ws_top,
    }


def compare_diag_lists(stock: list[dict[str, Any]], leap: list[dict[str, Any]], context: str) -> list[str]:
    diffs: list[str] = []
    if len(stock) != len(leap):
        diffs.append(f"{context}: diagnostic count differs (stock={len(stock)}, leap={len(leap)})")
        diffs.append(f"  stock: {json.dumps(stock, indent=2)}")
        diffs.append(f"  leap:  {json.dumps(leap, indent=2)}")
        return diffs
    for i, (s, l) in enumerate(zip(stock, leap)):
        if s != l:
            diffs.append(f"{context}[{i}] differs:\n  stock: {json.dumps(s)}\n  leap:  {json.dumps(l)}")
    return diffs


def parse_cmd(raw: str) -> list[str]:
    return raw.split()


def main() -> int:
    ap = argparse.ArgumentParser(description="Differential LSP harness: stock Lean vs leap")
    ap.add_argument("--stock", required=True, help="Stock server command, e.g. 'lean --server' or 'lake serve --'")
    ap.add_argument("--leap", required=True, help="Leap server command, e.g. '/path/to/leap-elab serve'")
    ap.add_argument(
        "--suite",
        choices=[
            "lifecycle",
            "diagnostics",
            "interactive",
            "widgets",
            "features",
            "refs",
            "stale-dep",
            "restart",
            "workspace",
        ],
        default="lifecycle",
    )
    ap.add_argument("--cwd", type=Path, help="Workspace directory (required for --suite workspace)")
    ap.add_argument("--file", type=Path, help="Target .lean file (required for --suite workspace)")
    ap.add_argument("--toolchain-dir", type=Path, help="If set, also verify bin/lean and bin/lake --version")
    ap.add_argument("--timeout", type=float, default=120.0)
    args = ap.parse_args()

    if args.toolchain_dir is not None:
        check_toolchain_versions(args.toolchain_dir)
        print(f"toolchain --version checks passed: {args.toolchain_dir}")

    stock_cmd = parse_cmd(args.stock)
    leap_cmd = parse_cmd(args.leap)

    if args.suite == "workspace":
        if not args.cwd or not args.file:
            ap.error("--suite workspace requires --cwd and --file")
        cwd = args.cwd.resolve()
        file_path = args.file.resolve()
        results: dict[str, dict[str, Any]] = {}
        for label, cmd in [("stock", stock_cmd), ("leap", leap_cmd)]:
            client = LspClient(cmd=cmd, cwd=cwd, label=label, timeout=args.timeout)
            try:
                client.start()
                results[label] = run_workspace_edit_session(client, file_path)
            finally:
                client.close()
                if os.environ.get("LEAP_LSP_STATS"):
                    for line in client.stderr_lines:
                        if "leap-lsp-stats:" in line:
                            print(line, file=sys.stderr)
        diffs: list[str] = []
        for key in ("open_diags", "err_diags", "fix_diags"):
            diffs.extend(compare_diag_lists(results["stock"][key], results["leap"][key], key))
        print(json.dumps({"stock_ms": results["stock"]["timings_ms"], "leap_ms": results["leap"]["timings_ms"]}, indent=2))
        if diffs:
            print("\n".join(diffs), file=sys.stderr)
            return 1
        print(f"PASS workspace ({file_path.name})")
        return 0

    if args.suite == "stale-dep":
        with tempfile.TemporaryDirectory(prefix="leap-lsp-stale-") as tmp:
            ws = Path(tmp) / "ws"
            (ws / "M3Ws").mkdir(parents=True)
            (ws / "lakefile.toml").write_text(
                'name = "M3Ws"\ndefaultTargets = ["M3Ws"]\n\n[[lean_lib]]\nname = "M3Ws"\n',
                encoding="utf-8",
            )
            (ws / "M3Ws.lean").write_text("import M3Ws.LibA\nimport M3Ws.LibB\n", encoding="utf-8")
            (ws / "M3Ws" / "LibA.lean").write_text("def secret : Nat := 10\n", encoding="utf-8")
            (ws / "M3Ws" / "LibB.lean").write_text(
                "import M3Ws.LibA\ndef check : Nat := secret\n#check secret\n",
                encoding="utf-8",
            )
            results: dict[str, dict[str, Any]] = {}
            for label, cmd in [("stock", stock_cmd), ("leap", leap_cmd)]:
                client = LspClient(cmd=cmd, cwd=ws, label=label, timeout=args.timeout)
                try:
                    client.start()
                    results[label] = run_stale_dep_session(client, ws)
                finally:
                    client.close()
            diffs: list[str] = []
            for key in ("v1_diags", "stale_diags", "after_edit_diags", "restarted_diags"):
                diffs.extend(compare_diag_lists(results["stock"][key], results["leap"][key], key))
            for key in ("idiags_has_stale", "didsave_has_stale"):
                if results["stock"][key] != results["leap"][key]:
                    diffs.append(
                        f"{key} differs: stock={results['stock'][key]} leap={results['leap'][key]}"
                    )
            print(json.dumps(results, indent=2))
            if diffs:
                print("\n".join(diffs), file=sys.stderr)
                return 1
            print("PASS stale-dep")
            return 0

    if args.suite == "restart":
        with tempfile.TemporaryDirectory(prefix="leap-lsp-restart-") as tmp:
            ws = Path(tmp) / "ws"
            (ws / "RestartWs").mkdir(parents=True)
            (ws / "RestartWs.lean").write_text("import RestartWs.Main\n", encoding="utf-8")
            results: dict[str, dict[str, Any]] = {}
            for label, cmd in [("stock", stock_cmd), ("leap", leap_cmd)]:
                results[label] = run_restart_session(cmd, ws, label, args.timeout)
            diffs: list[str] = []
            for key in (
                "init_goals_ok",
                "old_after_server_restart",
                "sid_changed_server_restart",
                "after_server_restart_ok",
                "inflight_code",
                "closed_file_code",
                "saw_cleared_stale",
                "saw_processing_before_done",
                "old_after_restart_file",
                "sid_changed_restart_file",
                "after_restart_file_ok",
                "rev_restart_file_ok",
                "old_after_rev_server",
                "rev_server_restart_ok",
            ):
                if results["stock"][key] != results["leap"][key]:
                    diffs.append(
                        f"{key} differs: stock={results['stock'][key]} leap={results['leap'][key]}"
                    )
            if results["leap"]["stderr_lines"]:
                diffs.append(f"leap printed unexpected stderr lines: {results['leap']['stderr_lines']!r}")
            print(json.dumps(results, indent=2))
            if diffs:
                print("\n".join(diffs), file=sys.stderr)
                return 1
            print("PASS restart")
            return 0

    if args.suite == "refs":
        with tempfile.TemporaryDirectory(prefix="leap-lsp-refs-") as tmp:
            ws = Path(tmp) / "ws"
            (ws / "RefsWs").mkdir(parents=True)
            (ws / "lakefile.toml").write_text(
                'name = "RefsWs"\ndefaultTargets = ["RefsWs"]\n\n[[lean_lib]]\nname = "RefsWs"\n',
                encoding="utf-8",
            )
            (ws / "RefsWs.lean").write_text("import RefsWs.LibA\nimport RefsWs.LibB\n", encoding="utf-8")
            (ws / "RefsWs" / "LibA.lean").write_text(
                "import Std\n\n"
                "def helper (x : Nat) : Nat := x + 1\n\n"
                "private def privHelper (y : Nat) : Nat := helper y + y\n",
                encoding="utf-8",
            )
            (ws / "RefsWs" / "LibB.lean").write_text(
                "import RefsWs.LibA\n\n"
                "def caller (a : Nat) : Nat := helper a + helper (a + 1)\n\n"
                "def topCaller (z : Nat) : Nat := caller z\n",
                encoding="utf-8",
            )
            results: dict[str, dict[str, Any]] = {}
            for label, cmd in [("stock", stock_cmd), ("leap", leap_cmd)]:
                client = LspClient(cmd=cmd, cwd=ws, label=label, timeout=args.timeout)
                try:
                    client.start()
                    results[label] = run_refs_session(client, ws)
                finally:
                    client.close()
            diffs: list[str] = []
            for key in (
                "refs_local_inc",
                "refs_local_noinc",
                "refs_helper_inc",
                "refs_helper_noinc",
                "prep_rename",
                "rename_cross",
                "rename_local",
                "rename_bad_is_err",
                "ch_helper",
                "ch_helper_in",
                "ch_caller",
                "ch_caller_in",
                "ch_caller_out",
                "mh_lib_b",
                "mh_b_imports",
                "mh_a_imports",
                "mh_a_imported_by",
                "ws_empty",
                "ws_helper",
                "ws_top",
            ):
                if results["stock"][key] != results["leap"][key]:
                    diffs.append(
                        f"{key} differs:\n  stock: {json.dumps(results['stock'][key])}\n  leap:  {json.dumps(results['leap'][key])}"
                    )
            print(json.dumps(results, indent=2))
            if diffs:
                print("\n".join(diffs), file=sys.stderr)
                return 1
            print("PASS refs")
            return 0

    with tempfile.TemporaryDirectory(prefix="leap-lsp-diff-") as tmp:
        cwd = Path(tmp)
        file_path = cwd / "Test.lean"
        file_path.write_text("", encoding="utf-8")
        runner = {
            "lifecycle": run_lifecycle_session,
            "diagnostics": run_diagnostics_session,
            "interactive": run_interactive_session,
            "widgets": run_widgets_session,
            "features": run_features_session,
        }[args.suite]
        results = {}
        for label, cmd in [("stock", stock_cmd), ("leap", leap_cmd)]:
            client = LspClient(cmd=cmd, cwd=cwd, label=label, timeout=args.timeout)
            try:
                client.start()
                results[label] = runner(client, file_path)
            finally:
                client.close()
                if os.environ.get("LEAP_LSP_STATS"):
                    for line in client.stderr_lines:
                        if "leap-lsp-stats:" in line:
                            print(line, file=sys.stderr)

        diffs = []
        if args.suite == "lifecycle":
            diffs.extend(compare_diag_lists(results["stock"]["v1_diags"], results["leap"]["v1_diags"], "v1_diags"))
        elif args.suite == "diagnostics":
            for key in ("v1_diags", "v2_diags", "v3_diags", "v4_diags"):
                diffs.extend(compare_diag_lists(results["stock"][key], results["leap"][key], key))
        elif args.suite == "widgets":
            for key in (
                "hover_option",
                "widgets_cmd",
                "widgets_shown",
                "widgets_hidden",
                "widget_source",
                "rpc_v1",
                "rpc_v2",
                "msg_interactive",
            ):
                if results["stock"][key] != results["leap"][key]:
                    diffs.append(
                        f"{key} differs:\n  stock: {json.dumps(results['stock'][key])}\n  leap:  {json.dumps(results['leap'][key])}"
                    )
        elif args.suite == "features":
            stock_comp = set(results["stock"]["comp_labels"])
            leap_comp = set(results["leap"]["comp_labels"])
            # Leap's base snapshot eagerly realizes Nat's 3 reserved inductive helpers; every stock
            # completion must appear and no other unexpected names may appear.
            allowed_extra = {"ctorIdx", "ctorElimType", "noConfusionType"}
            if not stock_comp.issubset(leap_comp) or not (leap_comp - stock_comp).issubset(allowed_extra):
                diffs.append(
                    f"comp_labels differs:\n  stock_only={sorted(stock_comp - leap_comp)}\n  leap_only={sorted(leap_comp - stock_comp)}"
                )
            for key in (
                "resolved_detail",
                "imp_has_std",
                "hl_var",
                "hl_def",
                "doc_sym",
                "folding",
                "sig_help",
                "sem_full",
                "sem_range",
                "inlay",
                "code_actions",
            ):
                if results["stock"][key] != results["leap"][key]:
                    diffs.append(
                        f"{key} differs:\n  stock: {json.dumps(results['stock'][key])}\n  leap:  {json.dumps(results['leap'][key])}"
                    )
        else:
            for key in (
                "hover_local",
                "hover_def",
                "def_import",
                "def_binder",
                "def_local",
                "def_core",
                "typedef_addone",
                "plain_goal_before",
                "plain_goal_after",
                "plain_term_goal",
                "igoals_before",
                "igoals_after",
                "iterm_goal",
                "idiags",
                "highlight_matches",
                "lazy_trace_nonempty",
                "popup",
                "rpc_goto",
                "invalid_session_code",
                "v2_prefix_hover",
                "v2_new_goal",
            ):
                if results["stock"][key] != results["leap"][key]:
                    diffs.append(
                        f"{key} differs:\n  stock: {json.dumps(results['stock'][key])}\n  leap:  {json.dumps(results['leap'][key])}"
                    )
        print(json.dumps(results, indent=2))
        if diffs:
            print("\n".join(diffs), file=sys.stderr)
            return 1
        print(f"PASS {args.suite}")
        return 0


if __name__ == "__main__":
    sys.exit(main())
