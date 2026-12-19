"""The script gate joins complete, synchronous per-command profiles."""
import contextlib
import io
from pathlib import Path
import runpy
import unittest

compare = runpy.run_path(str(Path(__file__).with_name("check-script.py")))["compare"]
STOCK = """{"k":0,"line":8,"kind":"Lean.runCmd","heartbeats":500,"end":"ok"}
{"k":1,"line":8,"kind":"Lean.runCmd","heartbeats":400,"end":"ok"}"""
LEAP = "Other\t0\t8\t999\tok\tasync\nProbe\t0\t8\t100\tok\tsync\nProbe\t1\t8\t400\tok\tsync"


class ScriptCounts(unittest.TestCase):
    def test_per_command_excess_despite_lower_total(self):
        log = io.StringIO()
        with contextlib.redirect_stderr(log):
            self.assertFalse(compare("Probe", STOCK, LEAP))
            self.assertTrue(compare("Probe", STOCK, LEAP.replace("400", "401")))
            self.assertTrue(compare("Probe", STOCK.replace("ok", "timeout"), LEAP))
            self.assertTrue(compare("Probe", STOCK, LEAP.replace("ok", "error")))
        self.assertIn("Probe\t1\t8\tLean.runCmd\t400\t401\t1\tover", log.getvalue())

    def test_incomplete_profiles(self):
        for rows in ("", LEAP + "\n" + LEAP, LEAP.replace("sync", "async"),
                     LEAP.replace("\t8\t", "\t9\t"), LEAP.replace("400", "-1")):
            with self.subTest(rows=rows), contextlib.redirect_stderr(io.StringIO()), self.assertRaises(ValueError):
                compare("Probe", STOCK, rows)
