#!/usr/bin/env bash
# Run with a release directory and its exact, unpublished native kit.
set -euo pipefail
root=$(realpath "$1")
archive=$(realpath "$2")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export HOME=$work/home
mkdir -p "$HOME" "$work/project"
cd "$work/project"
# Exercise the download path against the exact release bytes. Give a private
# copy a synthetic tag and keep the release under test untouched.
export LEAP_TEST_KIT=$archive
mkdir -p "$work/release/bin" "$work/stubs"
for component in toolchain sysroot elan programs src; do
  ln -s "$root/$component" "$work/release/$component"
done
cp -a "$root/bin/." "$work/release/bin/"
leap=$work/release/bin/leap
python3 - "$root/metadata.json" "$work/release/metadata.json" <<'PY'
import json, sys
from pathlib import Path
meta=json.loads(Path(sys.argv[1]).read_text())
Path("lean-toolchain").write_text(meta["toolchain"] + "\n")
series=meta["toolchain"].split(":v")[1].rsplit(".", 1)[0]
meta["tag"]=series + "-999.0"
Path(sys.argv[2]).write_text(json.dumps(meta))
PY
cat >"$work/stubs/curl" <<'CURL'
#!/usr/bin/env bash
set -eu
while [ "$#" -gt 0 ] && [ "$1" != --output ]; do shift; done
test "$#" = 3
case "$3" in
  https://github.com/zksecurity/leap/releases/download/*-999.0/leap-kit-*-999.0-linux-*.tar.zst) ;;
  *) exit 1 ;;
esac
cp "$LEAP_TEST_KIT" "$2"
CURL
chmod +x "$work/stubs/curl"
export PATH=$work/stubs:$PATH
cat >lakefile.toml <<'TOML'
name = "hello"
defaultTargets = ["hello"]

[[lean_lib]]
name = "Greetings"

[[lean_exe]]
name = "hello"
root = "Main"
TOML
echo 'def greeting := "hello"' > Greetings.lean
cat >Main.lean <<'LEAN'
import Greetings

def main (args : List String) : IO Unit := do
  IO.println (greeting ++ " " ++ String.intercalate " " args)
LEAN
build() { "$leap" --offline -j 2 build "$@"; }
run() { "$leap" --offline -j 2 exe hello "$@"; }
file=.lake/build/bin/hello
launcher() { tail -c8 "$file" | grep -qFx LEAPEXE1; }
build Greetings
test ! -e .lake/leap/executables
run one | grep -Fx 'hello one'
launcher
test ! -e "$HOME/.cache/leap/executable-kits"
if LEAP_TEST_KIT=Main.lean "$leap" -j 2 build >bad.log 2>&1; then
  echo 'damaged kit accepted' >&2
  exit 1
fi
grep -F 'SHA-256 mismatch' bad.log
launcher
"$leap" -j 2 build
if launcher; then echo 'expected a native executable' >&2; exit 1; fi
test "$("$file" two words)" = 'hello two words'
id=$(stat -c%i "$file")
build hello
run three | grep -Fx 'hello three'
test "$(stat -c%i "$file")" = "$id"
echo 'def greeting := "hi"' > Greetings.lean
run four | grep -Fx 'hi four'
launcher
test "$("$file" five)" = 'hi five'
build
if launcher; then echo 'expected a rebuilt native executable' >&2; exit 1; fi
test "$("$file" six)" = 'hi six'
echo 'def greeting := syntaxError' > Greetings.lean
if build; then echo 'invalid input succeeded' >&2; exit 1; fi
test "$("$file" seven)" = 'hi seven'

# An external archive, a raw object and a stripped link. Check that the kit
# alone is enough and that an object edit invalidates the previously linked file.
mkdir "$work/foreign"
cp lean-toolchain "$work/foreign/"
(
  cd "$work/foreign"
  cat >lakefile.toml <<'TOML'
name = "foreign"
[[lean_lib]]
name = "Base"
[[lean_exe]]
name = "foreign"
root = "Main"
moreLinkArgs = ["extra.o", "libadjust.a", "-s"]
TOML
  cat >Base.lean <<'LEAN'
module
public import Init
public section
initialize seed : IO.Ref UInt64 ← IO.mkRef 37
@[extern "extern_adjust"] opaque adjust (x : UInt64) : UInt64
def result (i : UInt64) : IO UInt64 := do
  return adjust ((← seed.get) + i)
LEAN
  cat >Main.lean <<'LEAN'
module
public import Base
public section
def main : IO Unit := do
  IO.println (← result 5)
LEAN
  kit=$(dirname "$(echo "$HOME"/.cache/leap/executable-kits/*/abi.tsv)")
  echo 'unsigned long long twice(unsigned long long x) {return 2*x;}' > twice.c
  PATH=/nonexistent "$kit/bin/clang" -c twice.c -o twice.o
  PATH=/nonexistent "$kit/bin/llvm-ar" rcs libadjust.a twice.o
  for n in 1 2; do
    echo "extern unsigned long long twice(unsigned long long);
          unsigned long long extern_adjust(unsigned long long x) {return twice(x)+$n;}" >extra.c
    PATH=/nonexistent "$kit/bin/clang" -c extra.c -o extra.o
    build foreign
    file=.lake/build/bin/foreign
    if launcher; then echo 'expected native external code' >&2; exit 1; fi
    test "$(PATH=/nonexistent "$file")" = "$((84+n))"
  done
  echo 'extern void lean_dynlib_get(void); void load(void) { lean_dynlib_get(); }' >loader.c
  PATH=/nonexistent "$kit/bin/clang" -c loader.c -o extra.o
  build foreign >external.log 2>&1 || { cat external.log; exit 1; }
  grep -F 'external code requires Lean' external.log
  launcher
)

# Simulate a release in which one reference has the wrong borrow convention.
# Change the private fixture's metadata and kit together, leaving the release alone.
echo 'def greeting := "hi"' > Greetings.lean
python3 - "$root" "$work/release" <<'PYTHON'
import hashlib, json, os, sys
from pathlib import Path
root, fixture = map(Path, sys.argv[1:])
meta = json.loads((root / "metadata.json").read_bytes())
kit = Path(os.environ["HOME"]) / ".cache/leap/executable-kits" / meta["executableKit"]
table = kit / "abi.tsv"
with table.open("a") as out:
    print("Init.System.IO", "l_IO_getStdout", "signature", sep="\t", file=out)
meta["executableAbi"] = hashlib.sha256(table.read_bytes()).hexdigest()
for file in [kit / "identity.json", fixture / "metadata.json"]:
    file.write_text(json.dumps(meta))
PYTHON
"$leap" --offline -j 2 build hello >refusal.log 2>&1 || { cat refusal.log; exit 1; }
grep -F 'l_IO_getStdout differs from stock Lean (signature)' refusal.log
launcher
test "$("$file" eight)" = 'hi eight'

leap=$root/bin/leap
printf '%s\n' 'import Lean' 'def main : IO Unit := IO.println "loader"' > Main.lean
build >loader.log 2>&1 || { cat loader.log; exit 1; }
grep -F 'using the launcher because' loader.log
launcher
test "$("$file")" = loader
