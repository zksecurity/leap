"""job.sh's checks and unit jobs with stand-ins for what they run: which part waits for which, and that a result is final."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

JOB = Path(__file__).resolve().parent / "job.sh"
# Every stand-in says when it starts and ends in EVENTS, takes NAME_SECONDS and until the event NAME_AFTER, and exits with
# NAME_STATUS.
STAND_IN = """#!/bin/bash
name=$1
echo "$name starts" >> "$EVENTS"
seconds=${name}_SECONDS after=${name}_AFTER status=${name}_STATUS
sleep "${!seconds:-0}"
until [ -z "${!after:-}" ] || grep -qx "${!after}" "$EVENTS"; do sleep 0.05; done
echo "$name ends" >> "$EVENTS"
exit "${!status:-0}"
"""
CARGO = """#!/bin/bash
[ "$1" = build ] || { [ "${PWD##*/}" = kernel ] && exec stand-in kernel; exec stand-in check; }
exec stand-in build
"""
# verdict.py: a failure for each shard that did not exit 0.
VERDICT = """import json, sys
shards = [line.split() for line in open(sys.argv[1] + '/shards.txt')]
failures = [{'part': name, 'item': ''} for name, status, *_ in shards if status != '0']
json.dump({'failures': failures}, open(sys.argv[1] + '/verdict.json', 'w'))
sys.exit(bool(failures))
"""


class Job(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.top = Path(tmp.name)
        self.out, self.events = self.top / "out", self.top / "events"
        self.out.mkdir()
        for name, text in {
            "bin/stand-in": STAND_IN, "bin/cargo": CARGO,
            "bin/lake": "#!/bin/bash\nif [ \"$1\" = exe ]; then printf '%s' \"${VIEWS_OUT:-}\"; exit \"${VIEWS_STATUS:-0}\"; fi\nexec stand-in lake\n",
            "bin/rustup": "#!/bin/bash\necho toolchain\n", "bin/git": "#!/bin/bash\necho 0123\n",
            "tree/leap/lean-meta/lean-toolchain": "leanprover/lean4:v4.0.0\n", "tree/kernel/x": "",
            "tree/leap/lean-rt/src/views.rs": "", "tree/leap/lean-rt/src/calls.rs": "", "tree/leap/lean-rt/src/overrides.rs": "",
            "tree/leap/pgo/profile.sh": "pgo_profile() { :; }\n",
            "tree/bench/gate/landing-guards.sh": "stand-in guards\n", "tree/bench/gate/unsafe-budget.py": "",
            "tree/bench/gate/script-tests.py": "import subprocess, sys\nsys.exit(subprocess.call(['stand-in', 'scripts']))\n",
            "tree/bench/gate/unit-tests.sh": 'mkdir -p "$1"; stand-in tests; s=$?; echo late > "$1/result"; exit $s\n',
            "tree/bench/ignored-tests.sh": "stand-in ignored\n",
            "tree/bench/gate/verdict.py": VERDICT,
        }.items():
            (self.top / name).parent.mkdir(parents=True, exist_ok=True)
            (self.top / name).write_text(text)
            (self.top / name).chmod(0o755)

    def job(self, name: str, inputs: str = "ready", **stand_ins: float | str) -> tuple[str, str, list[str]]:
        """The state and description of job NAME, and the events, of which it leaves none after its end."""
        (self.top / ".ci").mkdir()
        (self.top / ".ci/inputs").write_text(inputs)
        env = {**os.environ, "PATH": f"{self.top / 'bin'}:{os.environ['PATH']}", "HOME": str(self.top), "BASE": "base",
               "EVENTS": str(self.events), **{k: str(v) for k, v in stand_ins.items()}}
        # The output to a file, as a pipe would keep the call open for as long as anything runs beside the job.
        with open(self.top / "log", "w") as log:
            ended = subprocess.run(["bash", str(JOB), "run", name, str(self.out)], cwd=self.top / "tree", env=env,
                                   stdout=log, stderr=log, timeout=60).returncode
        self.assertIn(ended, (0, 1), (self.top / "log").read_text())

        def left() -> dict[str, str]:
            return {str(f): f.read_text() for f in [self.events, *self.out.rglob("*")] if f.is_file()}
        at_the_end = left()
        time.sleep(1.5)
        self.assertEqual(left(), at_the_end)
        status = json.loads((self.out / "status.json").read_text())
        return status["state"], status["description"], self.events.read_text().splitlines()

    def assertOrder(self, events: list[str], *order: str) -> None:
        self.assertEqual([e for e in events if e in order], list(order))

    def test_the_unit_tests_wait_for_leapmeta_and_the_build_but_not_for_the_checks(self) -> None:
        state, _, events = self.job("unit", lake_SECONDS=0.5, build_SECONDS=0.3, check_AFTER="tests ends")
        self.assertEqual(state, "success")
        self.assertOrder(events, "lake ends", "build starts", "build ends", "tests starts", "tests ends", "check ends", "ignored starts")

    def test_a_failed_check_is_final_while_the_tests_run(self) -> None:
        state, why, events = self.job("unit", check_AFTER="tests starts", check_STATUS=1, tests_SECONDS=60, scripts_SECONDS=60)
        self.assertEqual((state, why), ("failure", "Compilation failed (cargo check --all-targets)"))
        self.assertIn("tests starts", events)
        self.assertFalse({"tests ends", "scripts ends", "kernel starts"} & set(events))

    def test_a_failed_check_is_final_while_the_build_fails(self) -> None:
        state, why, _ = self.job("unit", guards_STATUS=1, build_SECONDS=0.8, build_STATUS=1)
        self.assertEqual((state, why.split(" (")[0]), ("failure", "Landing guards failed"))

    def test_either_part_s_failure_is_the_job_s(self) -> None:
        self.assertEqual(self.job("unit", tests_STATUS=1)[:2], ("failure", "Failed unit"))
        self.setUp()
        self.assertEqual(self.job("unit", ignored_STATUS=1)[:2], ("failure", "Failed ignored"))

    def test_the_parent_tells_what_failed_beside_it(self) -> None:
        self.assertEqual(self.job("unit", build_STATUS=1)[:2], ("failure", "Release build failed (cargo build --release)"))

    def test_data_that_did_not_come_is_the_runner_s_error(self) -> None:
        self.assertEqual(self.job("unit", inputs="failed")[:2], ("error", "The runner could not send the job's data"))

    def test_leapmeta_that_does_not_build_ends_either_job(self) -> None:
        for name in ("unit", "checks"):
            with self.subTest(name):
                self.setUp()
                state, why, events = self.job(name, lake_STATUS=1)
                self.assertEqual((state, why, events), ("failure", "LeapMeta build failed (lake build)", ["lake starts", "lake ends"]))

    def test_the_checks_job_runs_the_scripts_tests(self) -> None:
        self.assertEqual(self.job("checks", scripts_SECONDS=0.5)[0], "success")
        self.setUp()
        self.assertEqual(self.job("checks", scripts_STATUS=1)[1].split(" (")[0], "The scripts' own tests failed")

    def test_stale_generated_views_fails_checks(self) -> None:
        state, why, _ = self.job("checks", VIEWS_OUT="different\n")
        self.assertEqual(state, "failure")
        self.assertIn("leap/lean-rt/src/views.rs is not current", why)


if __name__ == "__main__":
    unittest.main()
