#!/usr/bin/env python3
"""Unit tests for bench/gate/thread-local-check.py."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "thread-local-check.py"
TABLE = "bench/gate/thread-locals.tsv"
HEADER = "# audit table\n"


class ThreadLocalCheckTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")
        self.write(
            "leap/src/ok.rs",
            "thread_local! {\n"
            "    static CACHE: u32 = 0;\n"
            "    pub(crate) static CURRENT: u32 = 0;\n"
            "}\n"
            "fn helper() {\n"
            "    std::thread_local! {\n"
            "        static SCRATCH: u32 = 0;\n"
            "    }\n"
            "}\n"
            "#[cfg(test)]\n"
            "thread_local! {\n"
            "    static TEST_HOOK: u32 = 0;\n"
            "}\n"
            "#[cfg(test)]\n"
            "mod tests {\n"
            "    thread_local! { static IN_MOD: u32 = 0; }\n"
            "}\n",
        )
        self.write(
            TABLE,
            HEADER
            + "leap/src/ok.rs\tCACHE\tper-thread\t-\timmutable thread cache\n"
            + "leap/src/ok.rs\tCURRENT\tper-fiber\tswap_context\tswapped on every fiber switch\n"
            + "leap/src/ok.rs\thelper::SCRATCH\tper-thread\t-\treused within non-yielding helper\n",
        )
        self.base = self.commit("base")

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def write(self, rel, text):
        p = self.repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def check(self, head):
        r = subprocess.run(
            [sys.executable, str(SCRIPT), "check", self.base, head],
            cwd=self.repo, capture_output=True, text=True,
        )
        return r.returncode, r.stderr

    def test_clean_baseline_and_test_only_sites_pass(self):
        self.assertEqual(self.check(self.base), (0, ""))
        self.write(
            "leap/src/ignored.rs",
            "// thread_local! { static COMMENTED: u32 = 0; }\n"
            "const DOC: &str = \"thread_local! { static LIT: u32 = 0; }\";\n"
            "#[test]\n"
            "fn standalone_test() { thread_local! { static T: u32 = 0; } }\n"
            "#[cfg(test)]\n"
            "#[allow(dead_code)]\n"
            "mod multi_attr_tests { thread_local! { static M: u32 = 0; } }\n",
        )
        self.write("leap/tests/it.rs", "thread_local! { static IT: u32 = 0; }\n")
        self.assertEqual(self.check(self.commit("ignored")), (0, ""))

    def test_unlisted_and_stale_fail(self):
        self.write("leap/src/new.rs", "thread_local! { static LEAK: u32 = 0; }\n")
        code, err = self.check(self.commit("unlisted"))
        self.assertEqual(code, 1)
        self.assertIn("leap/src/new.rs LEAK (unlisted thread_local! static)", err)

        self.write("leap/src/new.rs", "")
        self.write(
            TABLE,
            HEADER
            + "leap/src/ok.rs\tCACHE\tper-thread\t-\timmutable thread cache\n"
            + "leap/src/ok.rs\tCURRENT\tper-fiber\tswap_context\tswapped on every fiber switch\n"
            + "leap/src/ok.rs\thelper::SCRATCH\tper-thread\t-\treused within non-yielding helper\n"
            + "leap/src/ok.rs\tGONE\tper-thread\t-\told entry\n",
        )
        code, err = self.check(self.commit("stale"))
        self.assertEqual(code, 1)
        self.assertIn("leap/src/ok.rs GONE (stale entry", err)

    def test_validation_rejects_bad_class_swap_and_todo(self):
        bad_rows = [
            ("leap/src/ok.rs\tCACHE\tother\t-\treason\n", "invalid class"),
            ("leap/src/ok.rs\tCACHE\tper-thread\tswap_fn\treason\n", 'SWAP must be "-"'),
            ("leap/src/ok.rs\tCURRENT\tper-fiber\t-\treason\n", "must name where it is swapped"),
            ("leap/src/ok.rs\tCACHE\tper-thread\t-\tTODO: audit\n", "needs a non-TODO reason"),
        ]
        for bad, expected in bad_rows:
            base_rows = [
                "leap/src/ok.rs\tCACHE\tper-thread\t-\timmutable thread cache\n",
                "leap/src/ok.rs\tCURRENT\tper-fiber\tswap_context\tswapped on every fiber switch\n",
                "leap/src/ok.rs\thelper::SCRATCH\tper-thread\t-\treused within non-yielding helper\n",
            ]
            name = bad.split("\t")[1]
            rows = [bad if r.split("\t")[1] == name else r for r in base_rows]
            self.write(TABLE, HEADER + "".join(rows))
            code, err = self.check(self.commit(f"bad {expected}"))
            self.assertEqual(code, 1, err)
            self.assertIn(expected, err)

    def test_seed_preserves_existing_and_flags_new(self):
        self.write("leap/src/added.rs", "thread_local! { static FRESH: u32 = 0; }\n")
        self.git("add", "leap/src/added.rs")
        subprocess.run([sys.executable, str(SCRIPT), "seed"], cwd=self.repo, check=True)
        seeded = (self.repo / TABLE).read_text()
        self.assertIn("leap/src/ok.rs\tCURRENT\tper-fiber\tswap_context\tswapped on every fiber switch", seeded)
        self.assertIn("leap/src/added.rs\tFRESH\tper-thread\t-\tTODO:", seeded)
        code, err = self.check(self.commit("seeded todo"))
        self.assertEqual(code, 1)
        self.assertIn("needs a non-TODO reason", err)


if __name__ == "__main__":
    unittest.main()
