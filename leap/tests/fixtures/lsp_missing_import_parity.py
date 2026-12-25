"""Differential LSP test for workspace missing imports (#714):
1. Importing a nonexistent submodule covered by a workspace library (`import App.Missing`) reports
   Lake's setup-file failure text and setup header diagnostic range (both `always` and `never`,
   both inside a workspace module and in an external file, and ahead of unknown prefixes).
2. Importing a nonexistent submodule under a workspace root NOT covered by a workspace library
   (`import Tool.Missing` for a `lean_exe` root, `import Sub.Missing` for a `roots = ["Sub.A"]` lib)
   reports `object file '.../<Root>/Missing.olean' of module <Root>.Missing does not exist` even
   when leap built the workspace with `--no-olean` (no `.olean` files on disk under `LEAN_PATH`).
"""
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap_bin, stock_lake, stock_project, leap_project = sys.argv[1:]
stock_dir = Path(stock_project).resolve()
leap_dir = Path(leap_project).resolve()

JOB_COUNTER_RE = re.compile(r"^(\u2716 )\[\d+/\d+\]( Running )")


def normalize_setup_msg(msg: str, project_dir: Path) -> list[str]:
    """Normalize only Lake's polling-dependent `[k/n]` job counters and the project path."""
    out = []
    for line in msg.splitlines():
        line = JOB_COUNTER_RE.sub(r"\1[K/N]\2", line)
        out.append(line.replace(str(project_dir), "<PROJ>"))
    return out


def collect(cmd: list[str], project_dir: Path, extra_env: dict[str, str] | None = None) -> dict:
    out = {}
    check_file = project_dir / "App" / "Check.lean"
    outside_file = project_dir / "Outside.lean"
    for mode in ("always", "never"):
        client = LspClient(cmd, project_dir, env=extra_env)
        client.start()
        try:
            client.initialize(project_dir.as_uri())
            cases = [
                ("in_pkg_missing", check_file, "import App.Missing\ndef x := 1\n"),
                ("dep_missing", check_file, "import Dep.Missing\ndef x := 1\n"),
                ("self_import", check_file, "import App.Check\ndef x := 1\n"),
                ("outside_missing", outside_file, "import App.Missing\ndef x := 1\n"),
                ("two_missing", check_file, "import App.MissingA\nimport App.MissingB\ndef x := 1\n"),
                ("nonexistent_plus_buildable", check_file, "import NoSuch.Mod\nimport App.Missing\ndef x := 1\n"),
                ("shared_second_pkg_missing", check_file, "import Shared.Ok\ndef x := 1\n"),
                ("tool_missing", check_file, "import Tool.Missing\ndef x := 1\n"),
                ("sub_missing", check_file, "import Sub.Missing\ndef x := 1\n"),
                ("dep_sub_missing", check_file, "import DepSub.Missing\ndef x := 1\n"),
            ]
            ver = 1
            opened: set[str] = set()
            for name, path, text in cases:
                if mode == "never" and name not in ("in_pkg_missing", "tool_missing", "dep_sub_missing"):
                    continue
                uri = path.resolve().as_uri()
                if uri not in opened:
                    params: dict = {
                        "textDocument": {
                            "uri": uri,
                            "languageId": "lean4",
                            "version": ver,
                            "text": text,
                        },
                    }
                    if mode != "always":
                        params["dependencyBuildMode"] = mode
                    client.notify("textDocument/didOpen", params)
                    opened.add(uri)
                else:
                    client.did_change(uri, ver, [{"text": text}])
                client.wait_for_diagnostics(uri, ver)
                diags = client.diagnostics.get(uri)
                out[f"{mode}:{name}"] = [
                    (
                        d.get("range"),
                        d.get("fullRange"),
                        d.get("severity"),
                        normalize_setup_msg(d.get("message", ""), project_dir),
                    )
                    for d in diags
                ]
                ver += 1
            for uri in sorted(opened):
                client.did_close(uri)
            assert client.shutdown_and_exit() == 0
        finally:
            client.close()
    return out


stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_res = collect([stock_lake, "serve", "--", str(stock_dir)], stock_dir, extra_env=stock_env)
leap_res = collect([leap_bin, "serve"], leap_dir)

for key in sorted(stock_res):
    assert leap_res[key] == stock_res[key], (
        f"{key} mismatch:\nstock={stock_res[key]}\nleap={leap_res[key]}"
    )

# Confirm the setup-file cases emitted Lake's setup failure and the non-library built-root cases
# emitted `findOLean`'s object-file error despite leap having zero `.olean` files on disk.
assert any(
    line == "\u2716 [K/N] Running App.Missing"
    for line in leap_res["always:in_pkg_missing"][0][3]
), leap_res["always:in_pkg_missing"]
assert any(
    "error: App/Check.lean: bad import 'App.Missing'" in line
    for line in leap_res["always:in_pkg_missing"][0][3]
), leap_res["always:in_pkg_missing"]
assert any(
    "setup-file <PROJ>/App/Check.lean - --no-build --no-cache" in line
    for line in leap_res["never:in_pkg_missing"][0][3]
), leap_res["never:in_pkg_missing"]
assert not any(
    "bad import 'Shared.Ok'" in line
    for line in leap_res["always:shared_second_pkg_missing"][0][3]
), leap_res["always:shared_second_pkg_missing"]
assert leap_res["always:tool_missing"][0][3] == [
    "object file '<PROJ>/.lake/build/lib/lean/Tool/Missing.olean' of module Tool.Missing does not exist"
], leap_res["always:tool_missing"]
assert leap_res["always:sub_missing"][0][3] == [
    "object file '<PROJ>/.lake/build/lib/lean/Sub/Missing.olean' of module Sub.Missing does not exist"
], leap_res["always:sub_missing"]
assert leap_res["always:dep_sub_missing"][0][3] == [
    "object file '<PROJ>/dep/.lake/build/lib/lean/DepSub/Missing.olean' of module DepSub.Missing does not exist"
], leap_res["always:dep_sub_missing"]
