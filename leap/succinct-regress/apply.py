"""apply.py REPORT: apply the edits of a report of `leap succinct prove --json`, in the current directory."""
import hashlib, json, pathlib, sys
edits = json.load(open(sys.argv[1]))["edits"]
for e in edits:
    assert hashlib.sha256(pathlib.Path(e["file"]).read_bytes()).hexdigest() == e["sha256"], e["file"] + " has changed"
for e in edits:
    path = pathlib.Path(e["file"])
    text = path.read_bytes()
    path.write_bytes(text[:e["start"]] + e["replacement"].encode() + text[e["end"]:])
