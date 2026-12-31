"""Differential LSP test for rollback kernel refusal preservation and per-declaration limits.

Verifies that editing below declarations refused by the kernel (including `maxHeartbeats` and
`maxRecDepth` limits while workspace imports are in flight on open) never hides kernel refusals,
never drops per-declaration limits on resubmit, and never introduces spurious redeclaration errors.
"""
import os
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap_bin, stock_lake, leap_proj_arg, stock_proj_arg = sys.argv[1:]
leap_proj = Path(leap_proj_arg)
stock_proj = Path(stock_proj_arg)

HB_BODY = """\
set_option maxHeartbeats 100 in
theorem boundedHb : countDown 30000 = 0 := by proveLit 0

theorem useBounded : countDown 30000 = 0 := boundedHb
"""

REC_BODY = """\
set_option maxRecDepth 40 in
theorem boundedRec : nested 1000 = 0 := by proveLit 0

theorem useBounded : nested 1000 = 0 := boundedRec
"""

COMBINED_BODY = """\
theorem badThm : True := by badProof

set_option maxHeartbeats 100 in
theorem boundedHb : countDown 30000 = 0 := by proveLit 0

set_option maxRecDepth 40 in
theorem boundedRec : nested 1000 = 0 := by proveLit 0

theorem useAll : countDown 30000 = 0 ∧ nested 1000 = 0 := ⟨boundedHb, boundedRec⟩
"""


def norm_diags(diags: list[dict]) -> list[tuple[int, int, str]]:
    out = []
    for d in diags:
        sev = d.get("severity", 0)
        if sev not in (1, 2):
            continue
        line = d["range"]["start"]["line"]
        msg0 = d.get("message", "").splitlines()[0] if d.get("message") else ""
        out.append((line, sev, msg0))
    out.sort()
    return out


def run_sequence(
    cmd: list[str],
    proj: Path,
    import_line: str,
    versions: list[str],
    extra_env: dict[str, str] | None = None,
) -> list[list[tuple[int, int, str]]]:
    main_file = proj / "Main.lean"
    main_uri = main_file.resolve().as_uri()
    full_versions = [f"{import_line}\n\n{body}" for body in versions]
    main_file.write_text(full_versions[0])

    client = LspClient(cmd, proj, env=extra_env)
    client.start()
    try:
        client.initialize()
        results = []
        client.did_open(main_uri, full_versions[0], version=1)
        client.wait_for_diagnostics(main_uri, 1)
        results.append(norm_diags(client.diagnostics.get(main_uri)))
        for idx, text in enumerate(full_versions[1:], start=2):
            client.did_change(main_uri, idx, [{"text": text}])
            client.wait_for_diagnostics(main_uri, idx)
            results.append(norm_diags(client.diagnostics.get(main_uri)))
        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return results
    finally:
        client.close()


def clear_ws_kernels() -> None:
    home = os.environ.get("HOME")
    if home:
        shutil.rmtree(Path(home) / ".cache" / "leap" / "ws-kernels", ignore_errors=True)


stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}

# 1. Confirm `leap build` still reports both refusals on the heartbeat case.
(leap_proj / "Main.lean").write_text(f"import Dep\n\n{HB_BODY}")
build = subprocess.run(
    [leap_bin, "build", "Main"],
    cwd=leap_proj,
    capture_output=True,
    text=True,
)
assert build.returncode != 0, f"expected leap build to fail:\n{build.stdout}\n{build.stderr}"
combined_build = build.stdout + build.stderr
assert "(kernel) deterministic timeout" in combined_build, combined_build
assert "(kernel) unknown constant 'boundedHb'" not in combined_build, combined_build

# 2. Heartbeat limit case: didOpen, edit below, and append at EOF (need_kernel == false path).
hb_v1 = HB_BODY
hb_v2 = HB_BODY.replace("theorem useBounded", "theorem useBounded2")
hb_v3 = hb_v2 + "\ntheorem useBounded3 : countDown 30000 = 0 := boundedHb\n"
clear_ws_kernels()
stock_hb = run_sequence([stock_lake, "serve", "--", str(stock_proj)], stock_proj, "import Dep.Base", [hb_v1, hb_v2, hb_v3], extra_env=stock_env)
leap_hb = run_sequence([leap_bin, "serve"], leap_proj, "import Dep", [hb_v1, hb_v2, hb_v3])
assert leap_hb == stock_hb, f"maxHeartbeats mismatch:\nstock={stock_hb}\nleap={leap_hb}"
assert all(
    any("deterministic timeout" in m for _, _, m in v)
    and all("unknown constant 'boundedHb'" not in m and "already been declared" not in m for _, _, m in v)
    for v in leap_hb
), leap_hb

# 3. Recursion depth limit case: didOpen and edit below (must not emit spurious already-declared).
rec_v1 = REC_BODY
rec_v2 = REC_BODY.replace("theorem useBounded", "theorem useBounded2")
clear_ws_kernels()
stock_rec = run_sequence([stock_lake, "serve", "--", str(stock_proj)], stock_proj, "import Dep.Base", [rec_v1, rec_v2], extra_env=stock_env)
leap_rec = run_sequence([leap_bin, "serve"], leap_proj, "import Dep", [rec_v1, rec_v2])
assert leap_rec == stock_rec, f"maxRecDepth mismatch:\nstock={stock_rec}\nleap={leap_rec}"
assert all("already been declared" not in m for _, _, m in leap_rec[1]), leap_rec[1]

# 4. Combined bad proof + maxHeartbeats + maxRecDepth: didOpen and edit below.
comb_v1 = COMBINED_BODY
comb_v2 = COMBINED_BODY.replace("theorem useAll", "theorem useAll2")
clear_ws_kernels()
stock_comb = run_sequence([stock_lake, "serve", "--", str(stock_proj)], stock_proj, "import Dep.Base", [comb_v1, comb_v2], extra_env=stock_env)
leap_comb = run_sequence([leap_bin, "serve"], leap_proj, "import Dep", [comb_v1, comb_v2])
assert leap_comb == stock_comb, f"combined mismatch:\nstock={stock_comb}\nleap={leap_comb}"
assert all("unknown constant 'boundedHb'" not in m and "already been declared" not in m for _, _, m in leap_comb[1]), leap_comb[1]

# 5. Refused default values of structures, opaque constants and mutual blocks: didOpen and append at EOF.
refused_v1 = Path(__file__).with_name("refused_declarations.lean").read_text().removeprefix("import Lean\n")
refused_v2 = refused_v1 + "\ntheorem last : True := trivial\n"
clear_ws_kernels()
stock_refused = run_sequence([stock_lake, "serve", "--", str(stock_proj)], stock_proj, "import Lean", [refused_v1, refused_v2], extra_env=stock_env)
leap_refused = run_sequence([leap_bin, "serve"], leap_proj, "import Lean", [refused_v1, refused_v2])
assert leap_refused == stock_refused, f"refused declarations mismatch:\nstock={stock_refused}\nleap={leap_refused}"
for name in ["OpenDefault", "OpenChild", "TwoErrors"]:
    assert any(f"(kernel) declaration has free variables '{name}.y._default'" in m for _, _, m in leap_refused[1]), leap_refused[1]
