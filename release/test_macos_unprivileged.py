"""Tests of release/macos/unprivileged.sh with stubbed macOS admin commands."""
import os
import shutil
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SCRIPT = REPO / "release/macos/unprivileged.sh"


class UnprivilegedTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.home = self.tmp / "home"
        self.home.mkdir()
        self.fs = self.tmp / "fs"
        for sub in ("Users", "opt", "private/tmp", "private/var/tmp"):
            (self.fs / sub).mkdir(parents=True)
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        self.state = self.tmp / "state"
        self.state.mkdir()
        self.checkout = self.tmp / "repo"
        (self.checkout / "release/macos").mkdir(parents=True)
        (self.checkout / "release/aarch64").mkdir(parents=True)
        shutil.copy2(SCRIPT, self.checkout / "release/macos/unprivileged.sh")
        (self.checkout / "release/aarch64/site.sh").write_text(
            "#!/usr/bin/env bash\nmkdir -p \"$2/bin\"\necho 4.37-0.20\n"
        )
        (self.checkout / "release/fake_pkg.sh").write_text(
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            "out=$3\n"
            "mkdir -p \"$out\"\n"
            "echo \"ok:$2\" > \"$out/result.txt\"\n"
            "if [ \"${FAKE_SYMLINK:-0}\" = 1 ]; then ln -s /etc/passwd \"$out/badlink\"; fi\n"
        )
        self.release = self.tmp / "release"
        self.release.mkdir()
        self._install_stubs()

    def _write_exec(self, name: str, body: str) -> None:
        p = self.bin / name
        p.write_text(body)
        p.chmod(0o755)

    def _install_stubs(self) -> None:
        # id: succeeds if state/ci_uid exists OR while stale_id counter > 0; otherwise delegates to /usr/bin/id.
        self._write_exec(
            "id",
            f"""#!/usr/bin/env bash
if [ "${{1:-}}" = "ci" ]; then
  if [ -f "{self.state}/ci_uid" ]; then exit 0; fi
  if [ -f "{self.state}/stale_id" ]; then
    n=$(cat "{self.state}/stale_id")
    if [ "$n" -gt 0 ]; then
      echo $((n - 1)) > "{self.state}/stale_id"
      exit 0
    fi
  fi
  exit 1
fi
exec /usr/bin/id "$@"
""",
        )
        # dscacheutil: records flush calls
        self._write_exec(
            "dscacheutil",
            f"""#!/usr/bin/env bash
echo "$*" >> "{self.state}/dscacheutil_calls"
""",
        )
        # dscl: manages state/ci_uid
        self._write_exec(
            "dscl",
            f"""#!/usr/bin/env bash
set -euo pipefail
case "$*" in
  ". -list /Users UniqueID")
    echo "root 0"
    if [ -f "{self.state}/ci_uid" ]; then echo "ci $(cat "{self.state}/ci_uid")"; fi
    ;;
  ". -read /Users/ci")
    if [ -f "{self.state}/ci_uid" ]; then echo "RecordName: ci"; exit 0; fi
    exit 56
    ;;
  ". -create /Users/ci")
    : > "{self.state}/ci_uid"
    ;;
  ". -create /Users/ci UniqueID "*)
    uid="${{@: -1}}"
    echo "$uid" > "{self.state}/ci_uid"
    echo "$uid" >> "{self.state}/created_uids"
    ;;
  ". -delete /Users/ci")
    rm -f "{self.state}/ci_uid"
    if [ -n "${{STALE_ID_HITS:-}}" ]; then
      echo "$STALE_ID_HITS" > "{self.state}/stale_id"
    fi
    ;;
  *)
    ;;
esac
""",
        )
        # sudo: rewrites /Users/ci, /opt/leap, /private/tmp, /private/var/tmp into self.fs and handles pkill/pgrep/chown/find.
        self._write_exec(
            "sudo",
            f"""#!/usr/bin/env python3
import os, shutil, subprocess, sys
from pathlib import Path

fs = Path({str(self.fs)!r})
state = Path({str(self.state)!r})
args = sys.argv[1:]

def remap(arg: str) -> str:
    for prefix in ("/Users/ci", "/opt/leap", "/private/tmp", "/private/var/tmp"):
        if arg == prefix or arg.startswith(prefix + "/"):
            return str(fs / arg.lstrip("/"))
    return arg

if args[:2] == ["-u", "ci"]:
    cmd = args[2:]
    if cmd[:1] == ["env"] and "-i" in cmd:
        i = cmd.index("-i") + 1
        env = {{k: v for k, v in os.environ.items() if k in ("FAKE_SYMLINK", "PATH")}}
        while i < len(cmd) and "=" in cmd[i]:
            k, v = cmd[i].split("=", 1)
            if k == "HOME":
                v = remap(v)
            env[k] = v
            i += 1
        rest = [remap(a) for a in cmd[i:]]
        if rest[:1] == ["getconf"]:
            sys.exit(1)
        sys.exit(subprocess.run(rest, env=env).returncode)
    sys.exit(0)

tool = args[0]
if tool == "chown":
    sys.exit(0)
if tool == "dscl":
    sys.exit(subprocess.run([{str(self.bin / 'dscl')!r}, *args[1:]]).returncode)
if tool == "dscacheutil":
    sys.exit(subprocess.run([{str(self.bin / 'dscacheutil')!r}, *args[1:]]).returncode)
if tool == "pkill":
    (state / "pkill_calls").open("a").write(" ".join(args[1:]) + "\\n")
    sys.exit(0)
if tool == "pgrep":
    mode = os.environ.get("PGREP_MODE", "empty")
    if mode == "empty":
        sys.exit(1)
    if mode == "alive":
        sys.exit(0)
    if mode == "error":
        sys.exit(2)
    sys.exit(1)
if tool == "find":
    if "-user" in args:
        mode = os.environ.get("TMP_CLEAN_MODE", "ok")
        if mode == "fail_find":
            sys.exit(2)
        if mode == "leftover" and "-print" in args:
            print("/private/tmp/leftover")
            sys.exit(0)
        sys.exit(0)
    remapped = [remap(a) for a in args[1:]]
    sys.exit(subprocess.run(["/usr/bin/find", *remapped]).returncode)
remapped = [remap(a) for a in args[1:]]
sys.exit(subprocess.run([tool, *remapped]).returncode)
""",
        )

    def _run(self, out: Path, pkg: str = "pkg1", extra_env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        env = {
            **os.environ,
            "HOME": str(self.home),
            "PATH": f"{self.bin}:{os.environ['PATH']}",
            **(extra_env or {}),
        }
        return subprocess.run(
            ["bash", str(self.checkout / "release/macos/unprivileged.sh"), str(self.release), "", str(out), "fake_pkg.sh", pkg],
            env=env,
            capture_output=True,
            text=True,
        )

    def test_consecutive_runs_do_not_recycle_uids_and_clean_up(self) -> None:
        out1 = self.tmp / "out1"
        out2 = self.tmp / "out2"
        r1 = self._run(out1, "pkg1")
        self.assertEqual(r1.returncode, 0, r1.stderr)
        self.assertEqual((out1 / "result.txt").read_text().strip(), "ok:pkg1")
        r2 = self._run(out2, "pkg2")
        self.assertEqual(r2.returncode, 0, r2.stderr)
        self.assertEqual((out2 / "result.txt").read_text().strip(), "ok:pkg2")
        uids = (self.state / "created_uids").read_text().splitlines()
        self.assertEqual(uids, ["599", "600"])
        self.assertFalse((self.fs / "Users/ci").exists())
        self.assertFalse((self.fs / "opt/leap").exists())
        self.assertFalse((self.state / "ci_uid").exists())

    def test_failed_stop_prevents_copying_and_stops_batch(self) -> None:
        out1 = self.tmp / "out_alive"
        r = self._run(out1, "pkg1", {"PGREP_MODE": "alive"})
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("refusing to copy output", r.stderr)
        self.assertFalse(out1.exists())

    def test_pgrep_error_prevents_copying(self) -> None:
        out1 = self.tmp / "out_err"
        r = self._run(out1, "pkg1", {"PGREP_MODE": "error"})
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("pgrep -u 599 failed with exit 2", r.stderr)
        self.assertFalse(out1.exists())

    def test_temp_cleanup_failure_fails_run(self) -> None:
        for mode in ("fail_find", "leftover"):
            with self.subTest(mode=mode):
                out = self.tmp / f"out_{mode}"
                r = self._run(out, "pkg", {"TMP_CLEAN_MODE": mode})
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("cleanup failed", r.stderr)

    def test_existing_opt_leap_is_refused_without_deleting_it(self) -> None:
        marker = self.fs / "opt/leap/keep"
        marker.parent.mkdir(parents=True)
        marker.write_text("precious")
        r = self._run(self.tmp / "out_opt", "pkg")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("refusing existing /opt/leap", r.stderr)
        self.assertTrue(marker.is_file())

    def test_stale_opendirectory_cache_clears_after_flush(self) -> None:
        out = self.tmp / "out_stale"
        r = self._run(out, "pkg_stale", {"STALE_ID_HITS": "3"})
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual((out / "result.txt").read_text().strip(), "ok:pkg_stale")
        self.assertIn("-flushcache", (self.state / "dscacheutil_calls").read_text())

    def test_symlink_in_out_is_refused_and_still_cleans_up(self) -> None:
        out = self.tmp / "out_sym"
        r = self._run(out, "pkg", {"FAKE_SYMLINK": "1"})
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("wrote more than files", r.stderr)
        self.assertFalse(out.exists())
        self.assertFalse((self.fs / "Users/ci").exists())
        self.assertFalse((self.fs / "opt/leap").exists())


if __name__ == "__main__":
    unittest.main()
