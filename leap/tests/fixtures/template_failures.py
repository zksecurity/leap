"""Request a file worker while the template is loading and check the first JSON-RPC response, and that the server answers a
file's requests then."""
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

exe, template, name = sys.argv[1:]
home = Path.home()
programs = home / ".cache/leap/lsp-server"
# The template, then the set its base is of: the toolchain's, as its files say.
toolchain = Path(os.environ["LEAP_TOOLCHAIN"])
lossy = toolchain / "lossy-modules.txt"
base_set = {"manifest": (toolchain / "modules.txt").read_text(), "layers": None, "lossy": lossy.read_text() if lossy.exists() else None}
request = f"[{template},{json.dumps(base_set)}]"


def probe(target, *expected):
    tmp = home / target
    tmp.mkdir()
    evict = tmp / f"{name}.cache-evict"
    env = dict(os.environ, TMPDIR=str(tmp), LEAP_BUILD_CACHE=str(tmp / "snapshots"),
               LEAP_CACHE_EVICT=str(evict), LEAP_CACHE_FAILURE=str(tmp / f"{name}.cache-failure"),
               LD_PRELOAD=str(home / "faults.so"), FULL_PATH=target, IMAGE_ATTEMPTS=str(tmp / "attempts"))
    if target == "warm":
        del env["FULL_PATH"]
    with subprocess.Popen([exe, "lsp-template"], stdin=subprocess.PIPE, env=env) as child:
        try:
            child.stdin.write(request.encode())
            child.stdin.close()
            deadline = time.monotonic() + 180
            with socket.socket(socket.AF_UNIX) as stream:
                stream.settimeout(180)
                while True:
                    assert child.poll() is None and time.monotonic() < deadline, target
                    if target == "warm":
                        # Its place, not the staging directory beside it: stopped before that is published, the
                        # next template would build the program again, and lose that build's kernel worker instead.
                        if any(".tmp." not in p.parts[-3] for p in programs.glob("*/set/modules.txt")):
                            return
                    else:
                        try:
                            stream.connect("\0" + name)
                            break
                        except ConnectionRefusedError:
                            pass
                    time.sleep(0.02)
                stream.sendall(b"F")
                with stream.makefile("rb") as reader:
                    header = reader.readline()
                    assert header.startswith(b"Content-Length: ") and reader.readline() == b"\r\n", (target, header)
                    reply = json.loads(reader.read(int(header.split()[1])))
                assert reply["method"] == "$/leap/templateFailed", (target, reply)
                assert all(part in reply["params"]["message"] for part in expected), (target, reply)
                assert not list(tmp.glob("leap-lsp-base-*")), target
                assert not list(programs.glob("*.tmp.*")), target
                assert not list((tmp / "snapshots").glob("*.tmp")), target
                if target == "cache-incomplete":
                    assert evict.is_file() and child.wait(timeout=5) == 1
        finally:
            child.kill()


def server(target, *expected):
    """The requests for a file whose template fails are answered."""
    tmp = home / f"server-{target}"
    tmp.mkdir()
    (home / "lean").symlink_to(exe)
    client = LspClient([str(home / "lean"), "--server"], tmp, {"TMPDIR": str(tmp), "LEAP_BUILD_CACHE": str(tmp / "snapshots"),
                       "LD_PRELOAD": str(home / "faults.so"), "FULL_PATH": target})
    client.start()
    try:
        client.initialize()
        file = tmp / "Main.lean"
        file.write_text("def value := 1\n")
        client.did_open(file.as_uri(), file.read_text())
        document = {"textDocument": {"uri": file.as_uri()}, "position": {"line": 0, "character": 5}}
        sent = [client.request_async("textDocument/waitForDiagnostics", {"uri": file.as_uri(), "version": 1}),
                client.request_async("textDocument/hover", document)]
        for _, answers in sent:
            answer = answers.get(timeout=180)
            assert all(part in answer["error"]["message"] for part in expected), (target, answer)
        deadline = time.monotonic() + 30
        while not (shown := [d["message"] for d in client.diagnostics.get(file.as_uri())]) and time.monotonic() < deadline:
            time.sleep(0.02)
        assert len(shown) == 1 and all(part in shown[0] for part in expected), (target, shown)
    finally:
        client.close()


probe("cache-incomplete", "the leap cache: LeapServer is offline")
server("program-set", "modules.txt", "No space left on device")
probe("program-set", "modules.txt", "No space left on device")
# Only the template should need to write a kernel image, not its nested build.
probe("warm")
probe("lose-worker", "prepare dependency kernel image", "kernel worker")
