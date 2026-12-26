"""Exercise the release extractor with small GNU tar streams, including refused entries."""
import io
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

unpack = Path(sys.argv[1]).resolve()


def archive(*entries):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.GNU_FORMAT) as tar:
        for name, kind, target in [("release", tarfile.DIRTYPE, ""), *entries]:
            member = tarfile.TarInfo(name)
            member.type = kind
            member.linkname = target
            member.mode = 0o755
            member.size = 3 if kind == tarfile.REGTYPE else 0
            tar.addfile(member, io.BytesIO(b"abc"))
    return buf.getvalue()


def compress(data):
    return subprocess.check_output(["zstd", "-qc", "--check"], input=data)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    src = root / "release.tar.zst"
    outside = root / "outside"
    outside.write_bytes(b"untouched")

    def refused(data):
        src.write_bytes(data)
        with tempfile.TemporaryDirectory(dir=root) as dest:
            result = subprocess.run([unpack, src, dest], capture_output=True)
            assert result.returncode == 1, (result.returncode, result.stderr)
            assert outside.read_bytes() == b"untouched"

    file = ("release/tool", tarfile.REGTYPE, "")
    raw = archive(("release/command", tarfile.SYMTYPE, "tool"), file, ("release/copy", tarfile.LNKTYPE, file[0]))
    good = compress(raw)
    src.write_bytes(good)
    dest = root / "stage"
    dest.mkdir()
    subprocess.run([unpack, src, dest], check=True)
    tool = dest / file[0]
    assert tool.read_bytes() == b"abc" and tool.stat().st_mode & 0o100
    assert (tool.parent / "command").readlink() == Path("tool")
    assert (tool.parent / "copy").samefile(tool)
    assert subprocess.run([unpack, src, dest], capture_output=True).returncode == 1
    for data in (good[:-1], good + good, good + b"extra", compress(raw + b"garbage"), compress(raw[:2560])):
        refused(data)
    for path in (str(outside), "../outside", "release/../../outside"):
        for kind in (tarfile.SYMTYPE, tarfile.LNKTYPE):
            refused(compress(archive(file, ("release/link", kind, path))))
        refused(compress(archive(file, (path, tarfile.REGTYPE, ""))))
    refused(compress(archive(file, file)))
    refused(compress(archive(file, ("release/fifo", tarfile.FIFOTYPE, ""))))
    refused(compress(archive(file, ("release/link", tarfile.SYMTYPE, "tool"),
                             ("release/link/child", tarfile.REGTYPE, ""))))
