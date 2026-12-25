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

JOB_COUNTER_RE = re.compile(r"^(\u2716 )\[\d+/\d+\]( (?:Running|Building) )")
BUILD_TIME_RE = re.compile(r"^(\u2716 \[K/N\] Building .+?) \(\d+(?:\.\d+)?m?s\)$")


def normalize_setup_msg(msg: str, project_dir: Path) -> list[str]:
    """Normalize polling-dependent `[k/n]` job counters, wall-clock build durations, and the
    project path."""
    out = []
    for line in msg.splitlines():
        line = JOB_COUNTER_RE.sub(r"\1[K/N]\2", line)
        line = BUILD_TIME_RE.sub(r"\1", line)
        out.append(line.replace(str(project_dir), "<PROJ>"))
    return out


def collect(cmd: list[str], project_dir: Path, extra_env: dict[str, str] | None = None) -> dict:
    out = {}
    check_file = project_dir / "App" / "Check.lean"
    self_disk_file = project_dir / "App" / "SelfDisk.lean"
    self_missing_file = project_dir / "App" / "SelfMissing.lean"
    cyc_a_file = project_dir / "App" / "CycA.lean"
    pre_check_file = project_dir / "PreApp" / "Check.lean"
    pre_cyc_a_file = project_dir / "PreApp" / "CycA.lean"
    pre_imp_check_file = project_dir / "PreImpApp" / "Check.lean"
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
                ("on_disk_self_import", self_disk_file, "import App.SelfDisk\ndef s := 1\n"),
                ("self_buf_disk_missing", self_missing_file, "import App.SelfMissing\ndef sm := 1\n"),
                ("disk_self_from_other", check_file, "import App.SelfDisk\ndef x := 1\n"),
                ("mutual_cycle_member", cyc_a_file, "import App.CycB\ndef cycA := 1\n"),
                ("mutual_cycle_from_other", check_file, "import App.CycA\ndef x := 1\n"),
                ("mutual_cycle_tail", check_file, "import App.CycTail\ndef x := 1\n"),
                ("mutual_cycle_3hop", check_file, "import App.Cyc3A\ndef x := 1\n"),
                ("mutual_cycle_self_buf", cyc_a_file, "import App.CycA\ndef cycA := 1\n"),
                ("mutual_cycle_outside", outside_file, "import App.CycA\ndef x := 1\n"),
                ("precompile_cycle_member", pre_cyc_a_file, "import PreApp.CycB\ndef a := 1\n"),
                ("precompile_cycle_from_other", pre_check_file, "import PreApp.CycA\ndef x := 1\n"),
                ("precompile_imports_cycle", pre_imp_check_file, "import PreImpApp.CycA\ndef x := 1\n"),
                ("cross_lib_nonpre_imports_pre_cycle", check_file, "import PreApp.CycA\ndef x := 1\n"),
                ("transitive_missing", check_file, "import App.Mid\ndef x := 1\n"),
                ("transitive_missing_2hop", check_file, "import App.Mid2\ndef x := 1\n"),
                ("missing_plus_bad", check_file, "import App.Missing\nimport App.Bad\ndef x := 1\n"),
                ("missing_plus_bad_postpone", check_file, "import App.Missing\nimport Post.BadMod\ndef x := 1\n"),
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
                if mode == "never" and name not in (
                    "in_pkg_missing",
                    "on_disk_self_import",
                    "mutual_cycle_from_other",
                    "transitive_missing",
                    "missing_plus_bad",
                    "tool_missing",
                    "dep_sub_missing",
                ):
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

def canonicalize_concurrent_jobs(lines: list[str]) -> tuple[list[str], list[list[str]], list[str], list[str]]:
    """Canonicalize only the completion order of concurrent job blocks (`✖ [K/N] ...`) and failed
    target bullets (`- ...`) under `Some required targets logged failures:`, while keeping every
    line of every block verbatim."""
    prefix: list[str] = []
    blocks: list[list[str]] = []
    targets: list[str] = []
    suffix: list[str] = []
    in_targets = False
    for line in lines:
        if line == "Some required targets logged failures:":
            in_targets = True
            suffix.append(line)
            continue
        if in_targets:
            if line.startswith("- "):
                targets.append(line)
            else:
                suffix.append(line)
            continue
        if line.startswith("\u2716 [K/N] "):
            blocks.append([line])
        elif blocks:
            blocks[-1].append(line)
        else:
            prefix.append(line)
    return (prefix, sorted(blocks), sorted(targets), suffix)


for key in sorted(stock_res):
    if key in ("always:missing_plus_bad", "always:missing_plus_bad_postpone"):
        # Stock Lake runs the failing dependency and `setup-file` concurrently so their completion
        # order varies between runs; compare range/severity and every line of every block verbatim
        # modulo block order.
        assert len(leap_res[key]) == len(stock_res[key]) == 1, (stock_res[key], leap_res[key])
        assert leap_res[key][0][:3] == stock_res[key][0][:3], (stock_res[key], leap_res[key])
        assert canonicalize_concurrent_jobs(leap_res[key][0][3]) == canonicalize_concurrent_jobs(
            stock_res[key][0][3]
        ), f"{key} mismatch:\nstock={stock_res[key]}\nleap={leap_res[key]}"
        continue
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
    "error: App/SelfDisk.lean: bad import 'App.SelfDisk'" in line
    for line in leap_res["always:on_disk_self_import"][0][3]
), leap_res["always:on_disk_self_import"]
assert any(
    "error: App/SelfMissing.lean: bad import 'App.SelfMissing'" in line
    for line in leap_res["always:self_buf_disk_missing"][0][3]
), leap_res["always:self_buf_disk_missing"]
assert any(
    line == "error: build cycle detected:"
    for line in leap_res["always:mutual_cycle_member"][0][3]
), leap_res["always:mutual_cycle_member"]
assert any(
    line == "  app/+App.CycA:metaExportInfo"
    for line in leap_res["always:mutual_cycle_from_other"][0][3]
), leap_res["always:mutual_cycle_from_other"]
assert any(
    line == "error: App/CycTail.lean: bad import 'App.CycA'"
    for line in leap_res["always:mutual_cycle_tail"][0][3]
), leap_res["always:mutual_cycle_tail"]
assert any(
    line == "  app/+App.Cyc3C:precompileImports"
    for line in leap_res["always:mutual_cycle_3hop"][0][3]
), leap_res["always:mutual_cycle_3hop"]
assert any(
    line == "  app/+PreApp.CycB:transImports"
    for line in leap_res["always:precompile_cycle_from_other"][0][3]
), leap_res["always:precompile_cycle_from_other"]
assert any(
    line == "  app/+PreImpApp.CycB:transImports"
    for line in leap_res["always:precompile_imports_cycle"][0][3]
), leap_res["always:precompile_imports_cycle"]
assert any(
    line == "  app/+PreApp.CycB:transImports"
    for line in leap_res["always:cross_lib_nonpre_imports_pre_cycle"][0][3]
), leap_res["always:cross_lib_nonpre_imports_pre_cycle"]
assert any(
    line == "error: build cycle detected:"
    for line in leap_res["never:mutual_cycle_from_other"][0][3]
), leap_res["never:mutual_cycle_from_other"]
assert any(
    line == "\u2716 [K/N] Building App.Bad"
    for line in leap_res["always:missing_plus_bad"][0][3]
), leap_res["always:missing_plus_bad"]
assert any(
    line.startswith("trace: .> LEAN_PATH=") and " -c <PROJ>/.lake/build/ir/App/Bad.c " in line
    for line in leap_res["always:missing_plus_bad"][0][3]
), leap_res["always:missing_plus_bad"]
assert any(
    line.startswith("trace: .> LEAN_PATH=")
    and " -DrelaxedAutoImplicit=false -Dpp.all=true " in line
    and " -c " not in line
    and "--setup <PROJ>/.lake/build/ir/Post/BadMod.setup.json --json" in line
    for line in leap_res["always:missing_plus_bad_postpone"][0][3]
), leap_res["always:missing_plus_bad_postpone"]
assert any(
    "error: App/Mid.lean: bad import 'App.Missing'" in line
    for line in leap_res["always:transitive_missing"][0][3]
), leap_res["always:transitive_missing"]
assert any(
    "error: App/Mid2.lean: bad import 'App.Mid'" in line
    for line in leap_res["always:transitive_missing_2hop"][0][3]
), leap_res["always:transitive_missing_2hop"]
assert leap_res["never:missing_plus_bad"][0][3] == [
    'Imports are out of date and must be rebuilt; use the "Restart File" command in your editor.'
], leap_res["never:missing_plus_bad"]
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
