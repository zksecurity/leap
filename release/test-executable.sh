#!/usr/bin/env bash
# Run with a release directory, an unpublished native kit and its Lean patch.
set -euo pipefail
root=$(realpath "$1")
archive=$(realpath "$2")
export LEAP_TEST_PATCH=$3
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
python3 - "$root/metadata.json" "$work/release/metadata.json" "$LEAP_TEST_PATCH" <<'PY'
import json, sys
from pathlib import Path
meta=json.loads(Path(sys.argv[1]).read_text())
Path("lean-toolchain").write_text(f"leanprover/lean4:v{sys.argv[3]}\n")
for other in meta["patches"]:
    if other != sys.argv[3]:
        Path("other-patch").write_text(other)
        break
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
  */manifests/*.json.zst) echo "$3" >>"$HOME/requests"; printf 404; exit 0 ;;
  https://github.com/zksecurity/leap/releases/download/*-999.0/leap-kit-*-999.0-"$LEAP_TEST_PATCH"-linux-*.tar.zst) ;;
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

# Both package options and scoped options can postpone compilation. The
# emitter needs the resumed declarations, including the private helper.
mkdir "$work/postponed"
cp lean-toolchain "$work/postponed/"
(
  cd "$work/postponed"
  cat >lakefile.toml <<'TOML'
name = "postponed"
[[lean_lib]]
name = "Deferred"
leanOptions = { compiler.postponeCompile = true }
[[lean_exe]]
name = "delayed"
root = "Main"
TOML
  file=.lake/build/bin/delayed
  cat > Main.lean <<'LEAN'
import Deferred
def main : IO Unit := IO.println (deferred 5)
LEAN
  cat > Deferred.lean <<'LEAN'
module
private def helper (n : Nat) := n + 32
@[noinline] public def deferred (n : Nat) := helper n
LEAN
  check_resumed() {
    build delayed
    if launcher; then echo 'expected native code after resuming compilation' >&2; exit 1; fi
    test "$("$file")" = "$1"
  }
  check_resumed 37
  id=$(stat -c%i "$file")
  check_resumed 37
  test "$(stat -c%i "$file")" = "$id"
  sed -i '/^leanOptions =/d' lakefile.toml
  cat > Deferred.lean <<'LEAN'
module
set_option compiler.postponeCompile true in
@[noinline] public def deferred (n : Nat) := n + 33
LEAN
  check_resumed 38
  echo 'public def forceCompile : Nat := deferred 1' >>Deferred.lean
  check_resumed 38
)

# A library in a mixed build still requests its pinned dependency archive.
mkdir "$work/dep" "$work/mixed"
cp lean-toolchain "$work/dep/"
cp lean-toolchain "$work/mixed/"
(
  cd "$work/dep"
  printf '%s\n' 'name = "dep"' '[[lean_lib]]' 'name = "Dep"' >lakefile.toml
  echo 'def other := 1' >Dep.lean
  git init -q -b main
  git add .
  git -c user.name=test -c user.email=test@example.org commit -qm dep
  cd "$work/mixed"
  cat >lakefile.toml <<TOML
name = "mixed"
[[require]]
name = "dep"
git = "$work/dep"
rev = "main"
[[lean_lib]]
name = "Other"
[[lean_exe]]
name = "hello"
root = "Main"
TOML
  printf '%s\n' 'import Dep' 'example : other = 1 := rfl' >Other.lean
  # Read the linked runtime's patch. Identical C can link against different versions.
  echo 'def main : IO Unit := IO.println Lean.versionStringCore' >Main.lean
  "$work/release/bin/lake" update
  rm -f "$HOME/requests"
  "$leap" -j 2 build Other hello
  grep -q '/manifests/' "$HOME/requests"
  if launcher; then echo 'expected native code in mixed build' >&2; exit 1; fi
  test "$("$file")" = "$LEAP_TEST_PATCH"
  # The other patch has no kit here. A run must not keep the linked program
  # from this patch, even though no source file changed.
  if [[ -f "$work/project/other-patch" ]]; then
    other=$(cat "$work/project/other-patch")
    echo "leanprover/lean4:v$other" >lean-toolchain
    run | grep -Fx "$other"
    launcher
  fi
)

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
@[noinline, export test_result] def result (i : UInt64) : IO UInt64 := do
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
  grep -q '"test_result"' .lake/leap/executables/sources/*/record.json
  echo 'extern void lean_load_plugin(void); void load(void) { lean_load_plugin(); }' >loader.c
  PATH=/nonexistent "$kit/bin/clang" -c loader.c -o extra.o
  build foreign >external.log 2>&1 || { cat external.log; exit 1; }
  grep -F 'external code requires Lean' external.log
  launcher
  # Also verify an @[export] alias from loaders.tsv (not in the raw C LOADERS list).
  echo 'extern void lean_shell_main(void); void run_shell(void) { lean_shell_main(); }' >shell_ref.c
  PATH=/nonexistent "$kit/bin/clang" -c shell_ref.c -o extra.o
  build foreign >shell_alias.log 2>&1 || { cat shell_alias.log; exit 1; }
  grep -F 'may load modules at run time' shell_alias.log
  launcher
)

# A module root with a meta import of a project module whose compile-time code calls
# Lean.importModules still compiles natively.
mkdir "$work/meta_loader"
cp lean-toolchain "$work/meta_loader/"
(
  cd "$work/meta_loader"
  cat >lakefile.toml <<'TOML'
name = "meta_loader"
[[lean_lib]]
name = "MetaLoader"
[[lean_exe]]
name = "meta_exe"
root = "Main"
TOML
  file=.lake/build/bin/meta_exe
  cat >MetaLoader.lean <<'LEAN'
module
public import Lean.Environment
public meta import Lean
public def compileTimeLoad : IO Unit := do
  let _ ← Lean.importModules #[] {}
elab "meta_hello" : term => return Lean.mkStrLit "meta-loader-ok"
LEAN
  cat >Main.lean <<'LEAN'
module
public meta import MetaLoader
public def main : IO Unit := IO.println meta_hello
LEAN
  build meta_exe
  if launcher; then echo 'expected native code when loader is only in a meta import' >&2; exit 1; fi
  test "$("$file")" = meta-loader-ok
)

# Multiple executables in one workspace share compiled library `.c.o.export` objects.
mkdir "$work/multi_exe"
cp lean-toolchain "$work/multi_exe/"
(
  cd "$work/multi_exe"
  cat >lakefile.toml <<'TOML'
name = "multi_exe"
[[lean_lib]]
name = "Shared"
[[lean_exe]]
name = "exe_a"
root = "MainA"
[[lean_exe]]
name = "exe_b"
root = "MainB"
TOML
  echo 'def msg := "shared-v1"' > Shared.lean
  printf '%s\n' 'import Shared' 'def main : IO Unit := IO.println ("A:" ++ msg)' > MainA.lean
  printf '%s\n' 'import Shared' 'def main : IO Unit := IO.println ("B:" ++ msg)' > MainB.lean
  build exe_a
  file=.lake/build/bin/exe_a
  if launcher; then echo 'expected native exe_a' >&2; exit 1; fi
  test "$("$file")" = 'A:shared-v1'
  shared_o=".lake/leap/executables/$LEAP_TEST_PATCH/objects/Shared.c.o.export"
  test -f "$shared_o"
  stamp1=$(stat -c'%i %Y %y' "$shared_o")
  build exe_b
  file=.lake/build/bin/exe_b
  if launcher; then echo 'expected native exe_b' >&2; exit 1; fi
  test "$("$file")" = 'B:shared-v1'
  test "$(stat -c'%i %Y %y' "$shared_o")" = "$stamp1"
  echo 'def msg := "shared-v2"' > Shared.lean
  build exe_a
  file=.lake/build/bin/exe_a
  test "$("$file")" = 'A:shared-v2'
  stamp2=$(stat -c'%i %Y %y' "$shared_o")
  test "$stamp2" != "$stamp1"
  build exe_b
  file=.lake/build/bin/exe_b
  test "$("$file")" = 'B:shared-v2'
  test "$(stat -c'%i %Y %y' "$shared_o")" = "$stamp2"
)

# A module file with `meta import Lean` compiles natively without runtime Lean imports.
printf '%s\n' 'module' 'public meta import Lean' 'elab "mk_str" : term => return Lean.mkStrLit "meta-ok"' 'public def main : IO Unit := IO.println mk_str' > Main.lean
build
if launcher; then echo 'expected native code for meta import Lean' >&2; exit 1; fi
test "$("$file")" = meta-ok

# Direct CompactedRegion file serialization compiles natively.
cat > Main.lean <<'LEAN'
import Lean.CompactedRegion
unsafe def main : IO Unit := do
  let tmp : System.FilePath := "./_tmp_test_compact.olean"
  let f : Nat → Nat := fun n => n + 40
  let _ ← Lean.CompactedRegion.save tmp `t f #[] none true
  let (g, _r) ← Lean.CompactedRegion.read (α := Nat → Nat) tmp #[]
  IO.println (g 2)
  IO.FS.removeFile tmp
LEAN
build
if launcher; then echo 'expected native code for CompactedRegion save/read' >&2; exit 1; fi
test "$("$file")" = 42

# Actually calling Lean.importModules falls back to the launcher.
cat > Main.lean <<'LEAN'
import Lean.Environment
def main : IO Unit := do
  let _ ← Lean.importModules #[] {}
  IO.println "loader"
LEAN
build >loader.log 2>&1 || { cat loader.log; exit 1; }
grep -F 'may load modules at run time' loader.log
launcher
test "$("$file")" = loader

# Transitive core wrapper (Lean.withImportModules, specialized/inlined into a project library)
# falls back to the launcher.
cat > Greetings.lean <<'LEAN'
import Lean.Environment
unsafe def runViaWrapper : IO String :=
  Lean.withImportModules #[] {} fun _ => pure "wrapped-loader"
LEAN
cat > Main.lean <<'LEAN'
import Greetings
unsafe def main : IO Unit := do
  IO.println (← runViaWrapper)
LEAN
build >wrapper.log 2>&1 || { cat wrapper.log; exit 1; }
grep -F 'may load modules at run time' wrapper.log
launcher
test "$("$file")" = wrapped-loader

# Unapplied closure referencing Lean.importModules (PAP / Symbol edge, no direct call) falls back to the launcher.
echo 'def greeting := "hi"' > Greetings.lean
cat > Main.lean <<'LEAN'
import Lean.Environment
@[noinline] def maybeRun (run : Bool)
    (f : Array Lean.Import → Lean.Options → IO Lean.Environment) : IO Unit := do
  if run then
    let _ ← f #[] {}
  IO.println "pap-loader"
def main (args : List String) : IO Unit :=
  maybeRun (!args.isEmpty) (fun imports opts => Lean.importModules imports opts)
LEAN
build >pap.log 2>&1 || { cat pap.log; exit 1; }
grep -F 'may load modules at run time' pap.log
launcher
test "$("$file")" = pap-loader

# Restore hello for the ABI injection checks below.
cat > Main.lean <<'LEAN'
import Greetings

def main (args : List String) : IO Unit := do
  IO.println (greeting ++ " " ++ String.intercalate " " args)
LEAN

# Simulate a release in which one reference has the wrong borrow convention.
# Change the private fixture's metadata and kit together, leaving the release alone.
echo 'def greeting := "hi"' > Greetings.lean
inject() {
python3 - "$root" "$work/release" "$@" <<'PYTHON'
import hashlib, json, os, sys
from pathlib import Path
root, fixture = map(Path, sys.argv[1:3])
meta = json.loads((root / "metadata.json").read_bytes())
entry = meta["executableKits"][os.environ["LEAP_TEST_PATCH"]]
kit = Path(os.environ["HOME"]) / ".cache/leap/executable-kits" / entry["sha256"]
table = kit / "abi.tsv"
with table.open("a") as out:
    print(*sys.argv[3:], sep="\t", file=out)
entry["abi"] = hashlib.sha256(table.read_bytes()).hexdigest()
identity = kit / "identity.json"
identity.write_text(json.dumps({**json.loads(identity.read_bytes()), "abi":entry["abi"]}))
(fixture / "metadata.json").write_text(json.dumps(meta))
PYTHON
}
inject Init.System.IO l_IO_getStdout signature
"$leap" --offline -j 2 build hello >refusal.log 2>&1 || { cat refusal.log; exit 1; }
grep -F 'l_IO_getStdout differs from stock Lean (signature)' refusal.log
launcher
test "$("$file" eight)" = 'hi eight'

# Init.Prelude is only a transitive import. There is no reference to an
# individual initializer in this program.
inject Init.Prelude initialize_Init_Prelude module-init
build hello >init.log 2>&1 || { cat init.log; exit 1; }
grep -F 'Init.Prelude has different initializers from stock Lean' init.log
launcher
