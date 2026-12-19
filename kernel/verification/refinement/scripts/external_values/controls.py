"""Check that the Rust equations actually reject perturbed scalar and predicate bodies."""
from pathlib import Path
import re
import subprocess

from check_external_templates import GEN, MODELS, ROOT


HEADER = "import Kernel.FunsExternal\nopen Aeneas Aeneas.Std Result Kernel\n"


def verify(output, cases, comparison):
    probes = dict((name, equation) for name, equation in cases if name.startswith("flat."))
    checks = []
    for name in ("flat.HINTS", "flat.HINT_TABLE"):
        if name not in probes:
            # Transparent constants have no linked body to perturb.
            if re.search(rf"^def {re.escape(name)}\b", (GEN / "FunsExternal.lean").read_text(), re.M):
                raise ValueError(f"missing Rust witness for {name}")
            continue
        decl = re.search(rf"^def {re.escape(name)} .*", (GEN / "FunsExternal.lean").read_text(), re.M)
        if not decl:
            raise ValueError(f"missing linked body for {name}")
        source = decl[0]
        mutation, changed = re.subn(r"(?<=ok )(\d+)(?=#usize)", lambda m: str(int(m[1]) - 2), source)
        if changed != 1:
            raise ValueError(f"expected one literal body for {name}")
        checks.append((name, mutation, comparison(name, probes[name]), HEADER))
    name = "core.num.U8.is_ascii_digit"
    source = (MODELS / "Std.lean").read_text()
    decl = re.search(r"^def core\.num\.U8\.is_ascii_digit .*?\n\s*fun .*", source, re.M)[0]
    if decl.count("48 ≤ n.val") != 1:
        raise ValueError("the ASCII-digit control must change one endpoint")
    query, = [eq for n, eq in cases if n == name and " 48#u8 " in eq + " "]
    checks.append((name, decl.replace("48 ≤ n.val", "49 ≤ n.val"), comparison(name, query), HEADER))
    # The checked bodies of the three release-arithmetic models, against the release rows at overflowing operands.
    usize_max = "(UScalar.mk (BitVec.ofNat _ 18446744073709551615) : Usize)"
    for name, released, checked, operands in (
            ("Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add", "ok (Usize.wrapping_add x y)", "x + y", f" {usize_max} 1#usize)"),
            ("Shared1Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add", "ok (Usize.wrapping_add x y)", "x + y", f" {usize_max} 1#usize)"),
            ("U64.Insts.CoreOpsBitShlShared0U32U64.shl", "ok (U64.wrapping_shl x n)", "x <<< n", " 5#u64 64#u32)")):
        decl = re.search(rf"^def {re.escape(name)}\n.*\n\s*fun .*", source, re.M)[0]
        if decl.count(released) != 1:
            raise ValueError(f"the release-arithmetic control for {name} must replace its wrapping body")
        query, = [eq for n, eq in cases if n == name and f"{name}{operands}" in eq]
        # The rows use the probe prelude's `returns`.
        checks.append((name, decl.replace(released, checked), comparison(name, query),
                       (Path(__file__).parent / "prelude.lean").read_text()))
    for i, (name, body, eq, header) in enumerate(checks):
        tag = f"mutatedValue{i}"
        prefix = header + body.replace(name, tag, 1)
        file = output / f"Control{i}.lean"
        file.write_text(prefix + "\n" + eq.replace(name, tag) + "\n")
        expected_line = prefix.count("\n") + 2
        proc = subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(file)], cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (output / f"Control{i}.log").write_text(proc.stdout)
        errors = [int(x) for x in re.findall(r"^.*\.lean:(\d+):\d+: error", proc.stdout, re.M)]
        if proc.returncode != 1 or errors != [expected_line]:
            raise ValueError(f"Rust equation for {name} did not reject only its mutated value: {errors}")
        print(f"Negative control rejected {name} at the assertion, exit {proc.returncode}")
