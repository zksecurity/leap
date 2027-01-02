"""edits.py against a small server, which takes every line with `nope_undefined` for an error."""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import edits

SERVER = '''import json, sys
def read():
    n = 0
    while line := sys.stdin.buffer.readline().strip():
        n = int(line.split(b":")[1])
    return json.loads(sys.stdin.buffer.read(n)) if n else None
def send(**m):
    b = json.dumps(m).encode(); sys.stdout.buffer.write(b"Content-Length: %d\\r\\n\\r\\n" % len(b) + b); sys.stdout.buffer.flush()
text = ""
while m := read():
    p = m.get("params", {})
    if MODE == "silent": continue
    if m["method"] == "textDocument/didOpen": text = p["textDocument"]["text"]
    if m["method"] == "textDocument/didChange": text = p["contentChanges"][0]["text"]
    if m["method"] == "textDocument/waitForDiagnostics":
        found = [{"severity": 1, "message": "unknown nope_undefined", "range": {"start": {"line": i}}} for i, l in enumerate(text.split("\\n")) if "nope_undefined" in l and MODE != "deaf"]
        if found: found.append({"severity": 1, "message": "No goals to be solved", "range": {"start": {"line": found[0]["range"]["start"]["line"] + 1}}})
        if MODE == "always" or MODE == "stuck" and p["version"] > 1: found.append({"severity": 1, "message": "left over", "range": {"start": {"line": 0}}})
        if MODE == "elsewhere": found = [{**f, "range": {"start": {"line": 0 if i else 999}}} for i, f in enumerate(found)]
        d = {"uri": p["uri"], "version": p["version"]}
        if MODE == "unsaid" and p["version"] > 1 and not found: send(method="textDocument/publishDiagnostics", params={**d, "diagnostics": [], "isIncremental": True})
        else: send(method="textDocument/publishDiagnostics", params={**d, "diagnostics": found[:1]})
        send(method="textDocument/publishDiagnostics", params={**d, "diagnostics": found[1:], "isIncremental": True})
    if "id" in m: send(id=m["id"], result={})
'''
# As `lake serve`: it starts the server, in a session of its own as Lean's file workers are, on its own pipes, and waits for it.
LAUNCHER = 'import subprocess, sys; p = subprocess.Popen([sys.executable, "server.py"], start_new_session=True); open("pid", "w").write(str(p.pid)); p.wait()'
FILE = '''theorem short : True := by
  trivial

@[simp] theorem first (n : Nat) :
    n = n := by
  -- a comment
  have h := n
  cases h
  · rfl
  rfl

def two := 2

theorem later : two = 2 := by
  unfold two
  rfl
'''


class Edits(unittest.TestCase):
    def edited(self, mode: str, text: str = FILE, command: tuple[str, ...] = ('server.py',)) -> dict:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / 'server.py').write_text(f'MODE = {mode!r}\n{SERVER}')
            (Path(tmp) / 'A.lean').write_text(text)
            try:
                return edits.edited([sys.executable, *command], dict(os.environ), Path(tmp).resolve(), 'A.lean')
            finally:
                if (pid := Path(tmp) / 'pid').exists():
                    self.assertFalse(Path('/proc', pid.read_text()).exists())

    def test_the_theorems_with_two_tactics_side_by_side_are_edited(self) -> None:
        lines = FILE.split('\n')
        self.assertEqual([(lines[start], [lines[k].strip() for k in tactics], pad) for start, _, tactics, pad in edits.places(lines)],
                         [('@[simp] theorem first (n : Nat) :', ['have h := n', 'cases h', 'rfl'], '  '), ('theorem later : two = 2 := by', ['unfold two', 'rfl'], '  ')])

    def test_each_place_has_four_edits_and_one_error(self) -> None:
        found = self.edited('right', FILE + '\ntheorem far : two = 2 := by\n  unfold two\n  rfl\n' * 3)
        self.assertEqual((len(found['whole']), len(found['error'])), (8, 2))
        self.assertTrue(all(e <= w for e, w in zip(found['error'], found['whole'][2::4])))

    def test_wrong_messages_are_no_measurement(self) -> None:
        for mode, why in (('deaf', 'after .*nope_undefined'), ('stuck', "after 'skip'"), ('always', 'opens with errors'), ('elsewhere', 'after .*nope_undefined'), ('unsaid', 'no messages of version')):
            with self.subTest(mode=mode), self.assertRaisesRegex(edits.Failed, why):
                self.edited(mode)

    def test_a_server_ends_with_what_it_started_however_it_went(self) -> None:
        launched = ('-c', LAUNCHER)
        for command in (launched, ('-c', LAUNCHER.replace('p.wait()', 'sys.exit()'))):
            self.assertEqual(len(self.edited('right', command=command)['whole']), 8)
        for mode, why in (('deaf', 'after .*nope_undefined'), ('silent', 'the server was silent')):
            with self.subTest(mode=mode), mock.patch.object(edits, 'SILENCE', 1), self.assertRaisesRegex(edits.Failed, why):
                self.edited(mode, command=launched)

    def test_a_file_without_a_theorem_to_edit_is_refused(self) -> None:
        with self.assertRaisesRegex(edits.Failed, 'no theorem'):
            self.edited('right', 'def a := 1\n')


if __name__ == '__main__':
    unittest.main()
