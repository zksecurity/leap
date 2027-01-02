#!/usr/bin/env bash
# deferred-tier.sh: the leap cache's deferred tier end to end (leap/src/build/partial.rs). A producer builds a
# workspace whose dependency is a git package, itself on another git package, and packs each (`leap cache pack`): a
# manifest per package with a pack of its artifacts, and the dependency set's snapshot and kernel image, each in a pack
# that the manifest of the package that depends on the other alone names; a range-answering server serves the manifests, the
# packs and their deferred packs (deferred-tier/serve.py). Each consumer, in a home of its own on the checkout's toolchain
# set (deps/leap/NAME, NAME what `leapmeta-key.py dir HEAD` names), downloads it (`leap cache get`), which leaves the
# dependency's artifacts partial and the dependency set ready, and builds the workspace. A deferred part the build cannot have (the server down or
# serving corrupt suffixes, --offline, --no-cache) evicts its partial artifact, whose module then builds from source,
# as it would without the cache: each such build succeeds, with an online build's messages.
# - over the shipped kernel image, with the server down: the build fetches nothing, and the artifacts stay partial;
# - without the image, with the server down: the kernel replays the dependencies' sections, and their modules build
#   from source;
# - with a coverage gap, another dependency package built here over the downloaded one, with the server down: builds and the language server
#   fetch nothing and build no downloaded module;
# - a file that does not import the package of such a gap, whose modules it leaves unbuilt;
# - `get --full` before a first build, with a coverage gap, and after a get that ended before its marker;
# - reading a dependency's theorem proof, with the server down, serving corrupt suffixes, under --offline and
#   --no-cache (no request reaching the server), and up;
# - compiling a definition against a dependency's, which reads its cold entries, with the server down;
# - in the language server, the proof with the server down beside a file that needs no deferred part, a hover, which completes
#   the artifact of its constant's module alone, and a partial set without its kernel image;
# - `get` while Lake evaluates the workspace's lakefile, which begins to download by what its text says: the same requests and files as without,
#   and what the workspace turns out to need when the text misled it;
# - a workspace with a file of a name that a package's module looks for, and one in which a file of a package was changed: what fits is taken, the rest
#   is said once more by each get and not downloaded again;
# - a build that succeeds online, whose background completion (`leap cache complete`) completes the artifacts after it.
# - a baseline (`leap cache get --baseline=ID`): the dependencies as a published producer built them, the workspace's
#   dependency set as it is, offline too, refused when it or the workspace's inputs are not those it is of.
# It passes when each does.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$repo/leap/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
toolchain=$scratch/deps/leap/$name
[ -s "$toolchain/format" ] || { echo "deferred-tier: no artifact toolchain set $toolchain" >&2; exit 2; }
# The homes beside the toolchain set, on its filesystem: each dependency set a build places there links the set's
# artifacts, which another filesystem would copy (2 GB a set).
work=$(mktemp -d "$scratch/.deferred-tier.XXXXXX")
server=
# Ended in a section that makes directories read-only, it makes them writable first.
cleanup() { [ -z "$server" ] || kill "$server" 2> /dev/null || true; find "$work" -type d ! -perm -u+w -exec chmod u+w {} + 2> /dev/null || true; rm -rf "$work"; }
trap cleanup EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup} CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH LEAP_TOOLCHAIN
fail() { echo "deferred-tier: $*" >&2; exit 1; }
# home DIR: a fresh home on the toolchain set.
home() {
  mkdir -p "$1/.cache/leap/toolchains"
  ln -s "$toolchain" "$1/.cache/leap/toolchains/$LEAN_ELAN"
}
leap() { (exec -a leap "$leap" "$@"); }
# serve [corrupt]: (re)start the server of the packed archive, at the port it had first: the records of the partial
# artifacts name their suffixes' URL. LEAP_CACHE_URL names it.
port=0
serve() {
  stop
  rm -f "$work/ready"
  python3 -B "$here/deferred-tier/serve.py" "$work/served" "$port" "$work/ready" "$work/requests" "$@" & server=$!
  until [ -s "$work/ready" ]; do sleep 0.1; done
  port=$(cat "$work/ready")
  export LEAP_CACHE_URL=http://127.0.0.1:$port
}
stop() { [ -z "$server" ] || { kill "$server"; wait "$server" 2> /dev/null || true; server=; }; }

# The dependency's own dependency, a git package with a definition, and a module that nothing imports.
mkdir -p "$work/base"
printf 'import Lake\nopen Lake DSL\n\npackage base\n\n@[default_target]\nlean_lib Base where\n  globs := #[.andSubmodules `Base]\n' > "$work/base/lakefile.lean"
mkdir "$work/base/Base"
printf 'import Base\n\ntheorem Base.more : Base.one + 1 = 2 := by decide\n' > "$work/base/Base/More.lean"
printf 'def Base.one : Nat := 1\n' > "$work/base/Base.lean"
# Two modules of the module system, whose documentation an importer's language server finds at the server level.
printf 'module\n\n/-- The one below. -/\npublic theorem Base.below : 1 + 1 = 2 := rfl\n' > "$work/base/Base/Below.lean"
printf 'module\n\npublic import Base.Below\n\n/-- The one above. -/\npublic theorem Base.above : 1 + 1 = 2 := Base.below\n' > "$work/base/Base/Above.lean"
# As many modules as a dependency set needs that a build makes of the cached part of its dependencies (section 3), which Dep imports.
for i in $(seq 64); do
  printf 'theorem Base.m%s : 1 + 1 = 2 := rfl\n' "$i" > "$work/base/Base/M$i.lean"
  printf 'import Base.M%s\n' "$i"
done > "$work/base/Base/Many.lean"
# It looks for a file in the working directory, as Mathlib's docstrings do for docs/references.bib: the packages are built where there is none.
printf '\n#eval show IO Unit from do discard <| System.FilePath.pathExists "docs/cites.bib"\n' >> "$work/base/Base/Many.lean"
# A module that nothing imports, with a definition that says whether the file was there.
printf 'import Lean\n\nelab "cites!" : term => do return Lean.mkStrLit (if ← System.FilePath.pathExists "docs/cites.bib" then "there" else "missing")\n\ndef Base.cites : String := cites!\n' \
  > "$work/base/Base/Cites.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/base/"
git -C "$work/base" init -q -b main
git -C "$work/base" add -A
git -C "$work/base" -c user.name=t -c user.email=t@t commit -qm base
# A git package Dep requires and nothing imports, as Mathlib requires Cli: Dep's closure holds more than the workspace's
# dependency set, and Dep's archive still brings what a build derives from that set.
mkdir -p "$work/extra"
printf 'import Lake\nopen Lake DSL\n\npackage extra\n\n@[default_target]\nlean_lib Extra\n' > "$work/extra/lakefile.lean"
mkdir "$work/extra/Extra"
printf 'theorem Extra.zero : 0 = 0 := rfl\n' > "$work/extra/Extra/Zero.lean"
printf 'import Extra.Zero\n\ntheorem Extra.other : 0 = 0 := Extra.zero\n' > "$work/extra/Extra.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/extra/"
git -C "$work/extra" init -q -b main
git -C "$work/extra" add -A
git -C "$work/extra" -c user.name=t -c user.email=t@t commit -qm extra
# The dependency, a git package on Base: a theorem whose proof only reading its value needs, and a definition.
mkdir -p "$work/dep/Dep"
# Dep's modules take a native library, an empty archive as a stub extern_lib makes: their keys take its fingerprint.
printf 'import Lake\nopen Lake DSL\n\npackage dep\n\nrequire base from git "%s" @ "main"\nrequire extra from git "%s" @ "main"\n\n@[default_target]\nlean_lib Dep\n\nextern_lib depnative pkg :=\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib "depnative") #[]\n' "$work/base" "$work/extra" > "$work/dep/lakefile.lean"
printf 'import Base\nimport Base.Many\n\ndef Dep.val : Nat := 40 + Base.one\n\ntheorem Dep.val_pos : 0 < Dep.val := by decide\n' > "$work/dep/Dep/Basic.lean"
printf 'import Dep.Basic\n\ntheorem Dep.thm : Dep.val + 1 = 42 := by decide\n' > "$work/dep/Dep.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/dep/"
(export HOME=$work/dep-home; home "$HOME"; cd "$work/dep" && exec -a lake "$leap" update) > "$work/dep-update.log" 2>&1 ||
  { cat "$work/dep-update.log" >&2; fail "lake update of dep failed"; }
rm -rf "$work/dep/.lake"
git -C "$work/dep" init -q -b main
git -C "$work/dep" add -A
git -C "$work/dep" -c user.name=t -c user.email=t@t commit -qm dep
# The workspace: Root states a theorem about Dep's definition, which no compiler reads (compiling a definition that
# calls Dep's reads Dep's cold entries); Proof prints theorems of both of Dep's modules, their proofs with
# them, so that a frame of their deferred parts with one byte flipped has something wrong in it that the build reads.
mkdir -p "$work/ws"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/ws/"
printf 'import Lake\nopen Lake DSL\n\npackage ws\n\nrequire dep from git "%s" @ "main"\n\nlean_lib Root\nlean_lib Proof\nlean_lib Compiled\n' "$work/dep" > "$work/ws/lakefile.lean"
# Root, the default target, gives `cache get` the dependency modules it looks for in the user's cache.
sed -i 's/^lean_lib Root$/@[default_target]\nlean_lib Root/' "$work/ws/lakefile.lean"
printf 'import Dep\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > "$work/ws/Root.lean"
printf 'import Dep\n\n#print Dep.thm\n#print Dep.val_pos\n' > "$work/ws/Proof.lean"
printf 'import Dep\n\ndef Compiled.val : Nat := Dep.val + 1\n\n#eval Compiled.val\n' > "$work/ws/Compiled.lean"

# The producer: builds the workspace and packs its dependency.
export HOME=$work/producer
home "$HOME"
cp -r "$work/ws" "$work/producer-ws"
cd "$work/producer-ws"
(exec -a lake "$leap" update) > "$work/update.log" 2>&1 || { cat "$work/update.log" >&2; fail "lake update failed"; }
leap build @base > "$work/producer-base.log" 2>&1 || { cat "$work/producer-base.log" >&2; fail "the producer's build of base failed"; }
leap build Root Proof > "$work/producer.log" 2>&1 || { cat "$work/producer.log" >&2; fail "the producer's build failed"; }
# Two modules built again over the dependency set the first build made: this build makes the set's snapshot and kernel
# image, which the archive ships.
printf '\ntheorem Root.again : Dep.val = 41 := Root.val\n' >> Root.lean
printf '\n#check Dep.thm\n' >> Proof.lean
leap build Root Proof > "$work/producer-again.log" 2>&1 || { cat "$work/producer-again.log" >&2; fail "the producer's second build failed"; }
cp "$work/ws/Root.lean" "$work/ws/Proof.lean" .
leap build @extra > "$work/producer-extra.log" 2>&1 || { cat "$work/producer-extra.log" >&2; fail "the producer's build of extra failed"; }
for p in dep base extra; do
  leap cache pack "$work/served" $p >> "$work/pack.log" 2>&1 || { cat "$work/pack.log" >&2; fail "leap cache pack of $p failed"; }
done
grep -q "^packed dep .*with the set's snapshot and kernel image" "$work/pack.log" || { cat "$work/pack.log" >&2; fail "dep's archive has no kernel image"; }
grep -q "^packed base (70 modules, [0-9]* MB)" "$work/pack.log" || { cat "$work/pack.log" >&2; fail "base's archive does not hold base alone, without the set's derived files"; }
[ "$(find "$work/served" -path '*/manifests/*.json.zst' | wc -l)" = 3 ] || { find "$work/served" >&2; fail "not a manifest per package"; }
# Packed again, the same files make the same pack.
leap cache pack "$work/served-again" base > "$work/pack-again.log" 2>&1 || { cat "$work/pack-again.log" >&2; fail "leap cache pack of base again failed"; }
for f in $(cd "$work/served-again" && find . -path '*/packs/*.tar.zst'); do
  [ -e "$work/served/$f" ] || fail "base's pack is not the same packed again"
done

# consumer NAME [--full | --none]: a fresh home and copy of the workspace, its dependency downloaded partial, whole with --full, or not at all with
# --none: the packages `brings` alone, of which the workspace imports modules; HOME and the working directory its. The previous consumer's home and
# workspace go, each about 2 GB of what its builds derived.
# settle: what a build of the current consumer started apart from itself has ended (`leap cache complete` and `leap cache ready`, their pids in
# .lake/leap/completion.pid and ready.pid), so that it sends no request while another consumer counts them, and what it makes is there.
settle() {
  local f pid
  for f in .lake/leap/completion.pid .lake/leap/ready.pid; do
    [ -e "$f" ] || continue
    pid=$(cat "$f")
    while kill -0 "$pid" 2> /dev/null; do sleep 0.2; done
  done
}
# plan_of TARGET: the plan that the workspace shows is still the build's of TARGET alone, after what it started apart from itself has ended.
plan_of() {
  python3 -c 'import json, sys; sys.exit([t["target"] for t in json.load(open(".lake/leap/plan.json"))["targets"]] != sys.argv[1:])' "$1" ||
    fail "the plan of the build of $1 was replaced after it"
}
consumer= brings='dep base'
consumer() {
  [ ! -d .lake/leap ] || settle
  cd "$work"
  # A language server's worker may still be writing the previous home's cache: what it keeps goes with $work.
  [ -z "$consumer" ] || rm -rf "$work/$consumer" "$work/$consumer-ws" 2> /dev/null || true
  consumer=$1
  export HOME=$work/$1
  home "$HOME"
  # The workspace's sources and packages, without the producer's builds (its dependency set holds the toolchain's).
  mkdir "$work/$1-ws"
  tar -C "$work/producer-ws" --exclude=./.lake/leap --exclude=./.lake/build -cf - . | tar -C "$work/$1-ws" -xf -
  cd "$work/$1-ws"
  serve
  [ "${2:-}" != --none ] || return 0
  leap cache get "${@:2}" > "$work/$1-get.log" 2>&1 || { cat "$work/$1-get.log" >&2; fail "$1: leap cache get failed"; }
  [ "$(sed -n 's/^downloaded \([a-z]*\) (.*/\1/p' "$work/$1-get.log" | sort)" = "$(printf '%s\n' $brings | sort)" ] \
    || { cat "$work/$1-get.log" >&2; fail "$1: leap cache get did not download $brings"; }
  [ $# = 2 ] || ls "$HOME/.cache/leap/partial/"*.json > /dev/null 2>&1 || fail "$1: leap cache get left no partial artifact"
  prepared "$1" "$work/$1-get.log"
}
# prepared NAME LOG: a get that printed LOG prepared the dependencies for the first file once, and nothing failed in it.
prepared() {
  [ "$(grep -c "^Preparing the dependencies for the first file" "$2")" = 1 ] && ! grep -q "not prepared for the first file" "$2" \
    || { cat "$2" >&2; fail "$1: leap cache get did not prepare the dependencies"; }
}
# partial: how many of the downloaded artifacts are still partial.
partial() {
  python3 - "$HOME/.cache/leap" <<'PY'
import json, os, sys
cache = sys.argv[1]
d = os.path.join(cache, 'partial')
files = [(os.path.join(cache, 'artifacts', f[:-5] + '.oleap'), os.path.join(d, f)) for f in os.listdir(d) if f.endswith('.json')]
print(sum(os.path.getsize(a) == json.load(open(r))['cut'] for a, r in files if os.path.exists(a)))
PY
}
# set_links_partial: how many links of the downloaded artifacts in the user cache's dependency sets are partial.
set_links_partial() {
  python3 - "$HOME/.cache/leap" <<'PY'
import json, os, sys
cache = sys.argv[1]
cuts = {f[:-5]: json.load(open(os.path.join(cache, 'partial', f)))['cut'] for f in os.listdir(os.path.join(cache, 'partial')) if f.endswith('.json')}
n = 0
for root, _, names in os.walk(os.path.join(cache, 'sets')):
    for name in names:
        if name.endswith('.oleap') and name[:-6] in cuts and os.path.getsize(os.path.join(root, name)) == cuts[name[:-6]]:
            n += 1
print(n)
PY
}
# derived_recorded: a get recorded what a package's build derived as had (base's build derived nothing, which is recorded too).
derived_recorded() { grep -qs '"set"' "$HOME"/.cache/leap/downloads/*/*.derived; }
# cache_writable MODE: the directories of the home cache made read-only (a-w) or writable again (u+w): not its files, some of which are links of
# the toolchain's.
cache_writable() { find "$HOME/.cache/leap" -type d -exec chmod "$1" {} +; }
# derived_set: the dependency set dep's served manifest names what its build derived from.
derived_set() {
  python3 - "$work/served" <<'PY'
import json, os, subprocess, sys
served = sys.argv[1]
for d, _, fs in os.walk(served):
    for f in fs:
        if d.endswith('manifests') and f.endswith('.json.zst'):
            m = json.loads(subprocess.run(['zstd', '-dcq', os.path.join(d, f)], check=True, capture_output=True).stdout)
            if m['derived']:
                print(m['derived'][0]['set'])
                sys.exit()
sys.exit('no manifest names what a build derived')
PY
}
# images: how many kernel images of dependency sets the cache has.
images() { ls -d "$HOME"/.cache/leap/snapshots/*-image-*/ | wc -l; }
# no_cache_failure LOG: LOG reports no cache failure.
no_cache_failure() {
  ! grep -q "error: the leap cache: \|is not complete here" "$1" || { cat "$1" >&2; fail "$1 reports a cache failure"; }
}
# rebuilt LOG WHAT: LOG tells of an evicted artifact of WHAT, which builds from source, and of no cache failure.
rebuilt() {
  local cache_lines
  cache_lines=$(grep "the leap cache: " "$1" || true)
  grep -q -- "$2.*building it from source" <<< "$cache_lines" || { cat "$1" >&2; fail "$1 tells of no artifact of $2 building from source"; }
  no_cache_failure "$1"
}
# messages LOG FILE: the Lean messages LOG has of FILE.
messages() { grep -o "^\(info\|warning\|error\): $2:.*" "$1" || true; }
# same_messages LOG REFERENCE FILE: LOG has the Lean messages of FILE that REFERENCE, an online build's, has.
same_messages() {
  [ -n "$(messages "$2" "$3")" ] || { cat "$2" >&2; fail "$2 has no message of $3"; }
  diff <(messages "$1" "$3") <(messages "$2" "$3") >&2 || fail "$1 has other messages of $3 than the online build's $2"
}
# reproduced: how many evicted artifacts a source build made again, whole at their place: longer than their records'
# cut.
reproduced() {
  python3 - "$HOME/.cache/leap" <<'PY'
import json, os, sys
cache = sys.argv[1]
log = os.path.join(cache, 'partial', 'evictions')
hashes = set(open(log).read().split()) if os.path.exists(log) else set()
def whole(h):
    path = os.path.join(cache, 'artifacts', h + '.oleap')
    cut = json.load(open(os.path.join(cache, 'partial', h + '.json')))['cut']
    return os.path.exists(path) and os.path.getsize(path) > cut
print(f'{sum(whole(h) for h in hashes)} of {len(hashes)}')
PY
}

# 1. The shipped image: a build that reads no proof fetches nothing. The snapshot came with the visibility cache the
# producer's build added to it and its parser import plan, which this build reads rather than makes.
consumer image
ls "$HOME"/.cache/leap/snapshots/*/module-visibility.bin > /dev/null 2>&1 || fail "image: the get installed the snapshot without its visibility cache"
ls "$HOME"/.cache/leap/snapshots/*/parser-plan-*.bin > /dev/null 2>&1 || fail "image: the get installed the snapshot without its parser import plan"
# It also left the dependency set and the caches of its images, which the first start over it makes otherwise.
ready() { (cd "$HOME/.cache/leap" && ls -d sets/*/ startup/*/olean-entries.bin); }
ready_before=$(ready) || fail "image: the get left no dependency set, or none of its startup caches"
before=$(partial)
stop
leap build Root > "$work/image.log" 2>&1 || { cat "$work/image.log" >&2; fail "image: the build over the shipped image failed with the server down"; }
[ "$(ready | grep ^sets/)" = "$(grep ^sets/ <<< "$ready_before")" ] || fail "image: the first build made another dependency set than the get left"
[ "$(partial)" = "$before" ] || fail "image: the build completed artifacts ($before partial before, $(partial) after)"
no_cache_failure "$work/image.log"

# 1b. A top package a get took without what its build derived from the dependency set (as for another workspace, of
# which it was not the top package): with every module in the cache, a get downloads the derived files alone.
settle
serve
rm -rf "$HOME/.cache/leap/snapshots" "$HOME/.cache/leap/startup" "$HOME"/.cache/leap/downloads/*/*.derived
leap cache get > "$work/image-again-get.log" 2>&1 || { cat "$work/image-again-get.log" >&2; fail "image: leap cache get again failed"; }
grep -q "^downloaded what a build derived from dep's dependency set" "$work/image-again-get.log" \
  || { cat "$work/image-again-get.log" >&2; fail "image: a get with every module cached did not bring the missing derived files"; }
derived_recorded || fail "image: a get that brought the derived files recorded none as had"
! grep -q "^downloaded dep \|^downloaded base " "$work/image-again-get.log" || { cat "$work/image-again-get.log" >&2; fail "image: a get with every module cached downloaded a package again"; }
leap cache get > "$work/image-third-get.log" 2>&1 || fail "image: a third leap cache get failed"
! grep -q "^downloaded" "$work/image-third-get.log" || { cat "$work/image-third-get.log" >&2; fail "image: a get with everything cached downloaded"; }
# 1c. Derived files the cache let go since a get took them: the next get takes them again.
rm -rf "$HOME/.cache/leap/snapshots"
leap cache get > "$work/image-evicted-get.log" 2>&1 || { cat "$work/image-evicted-get.log" >&2; fail "image: leap cache get after the snapshots went failed"; }
grep -q "^downloaded what a build derived from dep's dependency set" "$work/image-evicted-get.log" \
  || { cat "$work/image-evicted-get.log" >&2; fail "image: a get did not bring the derived files the cache let go"; }

# 1c'. A get leaves ready what the workspace has by then, whatever it had to download: the set of the one module it imports, which comes alone;
# once it imports none, that of the derived files, which come with all of the packages only now; and its own again.
# To the end of what tail writes, which would fail if grep stopped at the first.
ends_in() { tail -qn 1 "$HOME"/.cache/leap/sets/*/modules.txt | grep "^$1 " > /dev/null; }
startups() { find "$HOME/.cache/leap/startup" -name olean-entries.bin | wc -l; }
printf 'import Base\n\ntheorem Root.one : Base.one = 1 := rfl\n' > "$work/producer-ws/Root.lean"
# The workspace imports base alone, and a file of it then modules of extra, a package that the get left in its archive: `lean` brings them, together.
# Those of dep, which are over native code that nothing has linked here, are not built, as in Lake. What this workspace completes is what it asked
# for; another one of the same home, which imports base alone too, leaves extra's artifacts as they are.
brings=base consumer unused
: > "$work/requests"
printf 'import Extra.Zero\nimport Extra\n\n#check Extra.other\n' > Scratch.lean
leap env lean Scratch.lean > "$work/unused.log" 2>&1 && grep -q "Extra.other : 0 = 0" "$work/unused.log" \
  || { cat "$work/unused.log" >&2; fail "unused: lean failed on a file that imports a package that the workspace does not"; }
[ "$(grep -c manifests "$work/requests")" = 1 ] || { cat "$work/requests" >&2; fail "unused: lean asked for more than one package once"; }
n=$(partial)
mkdir "$work/unused-other"
tar --exclude=./.lake/leap --exclude=./.lake/build -cf - . | tar -C "$work/unused-other" -xf -
(cd "$work/unused-other" && leap cache get && leap cache complete) > "$work/unused-other.log" 2>&1 || { cat "$work/unused-other.log" >&2; fail "unused: another workspace's get or completion failed"; }
[ "$(partial)" -gt 0 ] && [ "$(partial)" -lt "$n" ] || { cat "$work/unused-other.log" >&2; fail "unused: another workspace's completion left $(partial) of $n partial artifacts"; }
rm -rf "$work/unused-other"
leap cache complete > "$work/unused-complete.log" 2>&1 || { cat "$work/unused-complete.log" >&2; fail "unused: the completion failed"; }
[ "$(partial)" = 0 ] || { cat "$work/unused-complete.log" >&2; fail "unused: the completion left $(partial) partial artifacts"; }
printf 'import Dep\n' > Native.lean
! leap env lean Native.lean > "$work/unused-native.log" 2>&1 && grep -q "unknown module prefix 'Dep'" "$work/unused-native.log" \
  || { cat "$work/unused-native.log" >&2; fail "unused: lean found a module over native code that nothing has linked"; }
brings=base consumer changing
[ "$(find "$HOME/.cache/leap/artifacts" -name '*.oleap' | wc -l)" -lt 10 ] || fail "changing: the get brought more of base than the workspace imports"
cp "$work/ws/Root.lean" "$work/producer-ws/Root.lean"
ends_in Base || fail "changing: the get left no set of Base"
! ends_in Dep || fail "changing: the get made a set of Dep, which the workspace does not import"
before=$(startups)
printf 'def root := 1\n' > Root.lean
leap cache get > "$work/changing-none-get.log" 2>&1 || { cat "$work/changing-none-get.log" >&2; fail "changing: leap cache get without an import failed"; }
for p in "what a build derived from dep's dependency set" dep base; do
  grep -q "^downloaded $p" "$work/changing-none-get.log" || { cat "$work/changing-none-get.log" >&2; fail "changing: the get without an import did not bring $p"; }
done
ends_in Dep || { cat "$work/changing-none-get.log" >&2; tail -n 1 "$HOME"/.cache/leap/sets/*/modules.txt >&2; fail "changing: the get left no set for the derived files it brought"; }
[ "$(startups)" -gt "$before" ] || fail "changing: the get made no startup caches for the derived files it brought"
# With everything downloaded before, a get makes again what the cache has let go of, for the workspace without an import and with its own.
for has in none all; do
  rm -rf "$HOME/.cache/leap/sets"/* "$HOME/.cache/leap/startup"/*
  [ $has = none ] || cp "$work/ws/Root.lean" Root.lean
  leap cache get > "$work/changing-again-$has-get.log" 2>&1 || { cat "$work/changing-again-$has-get.log" >&2; fail "changing: leap cache get with everything cached failed ($has)"; }
  ! grep -q "^downloaded \|^Downloading \|warning:" "$work/changing-again-$has-get.log" || { cat "$work/changing-again-$has-get.log" >&2; fail "changing: a get with everything cached downloaded or warned ($has)"; }
  ends_in Dep && [ "$(startups)" -gt 0 ] || fail "changing: a get with everything cached left no set ready ($has)"
done
stop
leap build Root > "$work/changing.log" 2>&1 || { cat "$work/changing.log" >&2; fail "changing: the build failed with the server down"; }
no_cache_failure "$work/changing.log"

# 1c''. The workspace imports a part of dep: a get brings its modules and what a build derived from all of dep, which it takes by the header of
# the module that is not here, and leaves its own set ready. The build reads that image with no request. A file with other imports brings the module
# that it needs. (The files compile no definition, which would read the deferred parts of what it calls.)
printf 'import Dep.Basic\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > "$work/producer-ws/Root.lean"
consumer part
cp "$work/ws/Root.lean" "$work/producer-ws/Root.lean"
grep -q "^downloaded dep (1 modules" "$work/part-get.log" || { cat "$work/part-get.log" >&2; fail "part: the get did not bring one module of dep"; }
grep -q "^downloaded what a build derived from dep's dependency set" "$work/part-get.log" && ls -d "$HOME"/.cache/leap/snapshots/"$(derived_set)"-image-*/ > /dev/null \
  || { cat "$work/part-get.log" >&2; fail "part: the get did not take the image of all of dep"; }
ends_in Dep.Basic || fail "part: the get left no set of what the workspace imports"
! ends_in Dep || fail "part: the get made a set of a module that is not here"
stop
n=$(images)
leap build Root > "$work/part.log" 2>&1 || { cat "$work/part.log" >&2; fail "part: the build failed with the server down"; }
no_cache_failure "$work/part.log"
settle
[ "$(images)" = "$n" ] || fail "part: the build made an image beside the downloaded one"
printf 'import Dep\n\n#check Dep.thm\n' > Scratch.lean
# It says each time what is wrong: the module is in the leap cache, which can't be reached. A build says it before it builds the module from source.
for n in 1 2; do
  ! leap env lean Scratch.lean > "$work/part-offline.log" 2>&1 && grep -q "of module Dep does not exist" "$work/part-offline.log" \
    && grep -q "error: module Dep is in the leap cache, but .* not downloaded yet, and the leap cache can't be reached: curl: (7)" "$work/part-offline.log" && grep -q "leap cache get --full" "$work/part-offline.log" \
    && ! grep -q "builds a file's imports first" "$work/part-offline.log" \
    || { cat "$work/part-offline.log" >&2; fail "part: with the server down, lean did not say that the module is not downloaded ($n)"; }
done
cp Root.lean "$work/part-Root.lean"
printf 'import Dep\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > Root.lean
! leap cache get > "$work/part-offline-get.log" 2>&1 && grep -q "^warning: the leap cache can't be reached: curl: (7)" "$work/part-offline-get.log" && ! grep -q "are in the local cache" "$work/part-offline-get.log" \
  || { cat "$work/part-offline-get.log" >&2; fail "part: with the server down, a get did not say that it got nothing"; }
cp "$work/part-Root.lean" Root.lean
serve
: > "$work/requests"
leap env lean Scratch.lean > "$work/part-more.log" 2>&1 || { cat "$work/part-more.log" >&2; fail "part: lean failed on a file with other imports"; }
grep -q "Dep.thm : Dep.val + 1 = 42" "$work/part-more.log" || { cat "$work/part-more.log" >&2; fail "part: lean printed something else for a file with other imports"; }
# Not the manifest, which stays when there was no connection.
grep -q '\.singles$\|\.tar\.zst$' "$work/requests" && ! grep -q manifests "$work/requests" || { cat "$work/requests" >&2; fail "part: a file with other imports asked for more than its module"; }
# Now all that the derived files are of is here: the completion leaves its set ready, over which `lean` checks files with no request and no set
# of the file's own, and makes it again when the cache has let go of it.
leap cache complete > "$work/part-complete.log" 2>&1 || { cat "$work/part-complete.log" >&2; fail "part: the completion failed"; }
ends_in Dep || { cat "$work/part-complete.log" >&2; fail "part: the completion left no set for the derived files"; }
stop
for has in both none; do
  [ $has = both ] || rm -rf "$HOME/.cache/leap/sets"/* "$HOME/.cache/leap/startup"/*
  before=$(ls "$HOME/.cache/leap/sets")
  for file in Scratch.lean .lake/packages/dep/Dep.lean; do
    leap env lean $file > "$work/part-$has.log" 2>&1 || { cat "$work/part-$has.log" >&2; fail "part: lean $file failed with the server down ($has)"; }
    no_cache_failure "$work/part-$has.log"
    [ $file != Scratch.lean ] || grep -q "Dep.thm : Dep.val + 1 = 42" "$work/part-$has.log" || { cat "$work/part-$has.log" >&2; fail "part: lean printed something else ($has)"; }
  done
  if [ $has = both ]; then [ "$(ls "$HOME/.cache/leap/sets")" = "$before" ] || fail "part: a file made a set of its own"
  else ends_in Dep && [ "$(ls "$HOME/.cache/leap/sets" | wc -l)" = 1 ] || fail "part: the files made other sets than that of the derived files"; fi
done
# A set that a process still writes, whole but not yet in its place, is taken by none.
set=$HOME/.cache/leap/sets/$(ls "$HOME/.cache/leap/sets")
mv "$set" "$set.tmp.1"
leap env lean Scratch.lean > "$work/part-writing.log" 2>&1 || { cat "$work/part-writing.log" >&2; fail "part: lean failed beside a set being written"; }
[ -d "$set" ] || fail "part: a file took a set that was being written"
rm -rf "$set.tmp.1"

# The language server opens a file of the package that the workspace imports none of, whose module the package's image has.
settle
printf 'import Dep.Basic\n\ntheorem Root.val : Dep.val = 41 := rfl\n\n#check Root.val\n' > Root.lean
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Root.lean -- .lake/packages/dep/Dep.lean@Dep.val > "$work/part-editor.log" 2>&1 || { cat "$work/part-editor.log" >&2; fail "part: the language server failed on a file of the package"; }
[ "$(grep '^[A-Za-z]*\.lean: ' "$work/part-editor.log" | grep -v '^Dep.lean: hover: .*Dep.val : Nat')" = 'Root.lean: Root.val : Dep.val = 41' ] && grep -q '^Dep.lean: hover: .*Dep.val : Nat' "$work/part-editor.log" \
  || { cat "$work/part-editor.log" >&2; fail "part: the language server showed something else for a file of the package"; }
no_cache_failure "$work/part-editor.log"

# 1d. A snapshot that is not the one a build writes, the rest of the derived files good: a snapshot without nodes.bin,
# its seal listing it no more, and one with a module-visibility.bin (the visibility cache a process adds to its snapshot
# after its seal, which the pack carries) of junk, its seal not listing it and listing it, and one of a visibility cache
# that decodes but is of other modules than the set's. A get installs the image and not the snapshot, and records nothing as
# had; the build makes the snapshot itself.
# tamper HOW: dep's manifest naming a snapshot pack changed so (drop-nodes, extra-file, sealed-extra-file,
# other-set-file or junk-parser-plan); its original kept beside it.
tamper() {
  python3 - "$work/served" "$1" <<'PY'
import hashlib, io, json, os, shutil, subprocess, sys, tarfile
served, how = sys.argv[1], sys.argv[2]
manifests = [os.path.join(d, f) for d, _, fs in os.walk(served) for f in fs if f.endswith('.json.zst') and d.endswith('manifests')]
for path in manifests:
    m = json.loads(subprocess.run(['zstd', '-dcq', path], check=True, capture_output=True).stdout)
    if m['derived'] and m['derived'][0]['snapshot']:
        break
else:
    sys.exit('no manifest names a snapshot')
if not os.path.exists(path + '.orig'):
    shutil.copy(path, path + '.orig')
packs = os.path.join(os.path.dirname(os.path.dirname(path)), 'packs')
tar = subprocess.run(['zstd', '-dcq', os.path.join(packs, m['derived'][0]['snapshot'] + '.tar.zst')], check=True, capture_output=True).stdout
members = []
with tarfile.open(fileobj=io.BytesIO(tar)) as t:
    for info in t.getmembers():
        members.append((info, t.extractfile(info).read() if info.isfile() else None))
out = io.BytesIO()
with tarfile.open(fileobj=out, mode='w', format=tarfile.USTAR_FORMAT) as t:
    snapshot = None
    for info, data in members:
        name = os.path.basename(info.name)
        snapshot = os.path.dirname(info.name)
        if how == 'drop-nodes' and name == 'nodes.bin':
            continue
        if how == 'junk-parser-plan' and name.startswith('parser-plan-'):
            data = b'junk'
            info.size = len(data)
        # The producer's visibility cache, which the junk one below replaces.
        if how in ('extra-file', 'sealed-extra-file', 'other-set-file') and name == 'module-visibility.bin':
            continue
        if how == 'drop-nodes' and name == 'snapshot.json':
            seal = json.loads(data)
            del seal['files']['nodes.bin']
            data = json.dumps(seal).encode()
            info.size = len(data)
        if how == 'sealed-extra-file' and name == 'snapshot.json':
            seal = json.loads(data)
            seal['files']['module-visibility.bin'] = 4
            data = json.dumps(seal).encode()
            info.size = len(data)
        t.addfile(info, io.BytesIO(data) if data is not None else None)
    if how in ('extra-file', 'sealed-extra-file'):
        info = tarfile.TarInfo(snapshot + '/module-visibility.bin')
        info.size = 4
        t.addfile(info, io.BytesIO(b'junk'))
    if how == 'other-set-file':
        # A visibility cache that decodes, of no modules: an empty name delta and seven zero counts.
        data = b'LMVB0001' + (8).to_bytes(4, 'little') + bytes(8 + 7 * 4)
        info = tarfile.TarInfo(snapshot + '/module-visibility.bin')
        info.size = len(data)
        t.addfile(info, io.BytesIO(data))
packed = subprocess.run(['zstd', '-q', '-c'], input=out.getvalue(), check=True, capture_output=True).stdout
pack_id = hashlib.sha256(packed).hexdigest()
open(os.path.join(packs, pack_id + '.tar.zst'), 'wb').write(packed)
m['derived'][0]['snapshot'] = pack_id
compressed = subprocess.run(['zstd', '-q', '-c'], input=json.dumps(m).encode(), check=True, capture_output=True).stdout
open(path, 'wb').write(compressed)
PY
}
# untamper: dep's manifest as packed.
untamper() { for f in $(find "$work/served" -name '*.json.zst.orig'); do mv "$f" "${f%.orig}"; done; }
for how in drop-nodes extra-file sealed-extra-file other-set-file; do
  settle
  tamper $how
  consumer "snapshot-$how"
  grep -q "warning: the leap cache: dep: .*the snapshot: " "$work/snapshot-$how-get.log" \
    || { cat "$work/snapshot-$how-get.log" >&2; fail "snapshot-$how: a get took the snapshot or told of no failure"; }
  ls "$HOME"/.cache/leap/snapshots/"$(derived_set)"-image-*/kernel.image > /dev/null 2>&1 || fail "snapshot-$how: the image did not install beside the refused snapshot"
  ! derived_recorded || fail "snapshot-$how: a get with a refused snapshot recorded the derived files as had"
  leap build Root > "$work/snapshot-$how.log" 2>&1 || { cat "$work/snapshot-$how.log" >&2; fail "snapshot-$how: the build without the snapshot failed"; }
  untamper
done
# 1e. A parser import plan of junk under its own name: the snapshot installs, and the get, which leaves the set ready,
# makes the plan again rather than abort on it.
settle
tamper junk-parser-plan
consumer snapshot-junk-parser-plan
! grep -q "warning: the leap cache: dep: .*the snapshot: " "$work/snapshot-junk-parser-plan-get.log" \
  || { cat "$work/snapshot-junk-parser-plan-get.log" >&2; fail "junk-parser-plan: a get refused the snapshot"; }
plans=$(ls "$HOME"/.cache/leap/snapshots/*/parser-plan-*.bin) || fail "junk-parser-plan: the get left no parser plan"
for plan in $plans; do
  [ "$(head -c 8 "$plan")" = LEAPEXP1 ] || fail "junk-parser-plan: the get did not make the plan again"
done
leap build Root > "$work/snapshot-junk-parser-plan.log" 2>&1 || { cat "$work/snapshot-junk-parser-plan.log" >&2; fail "junk-parser-plan: the build after it failed"; }
untamper

# 1f. The download begins while Lake evaluates the workspace's lakefile, which here goes on until the test lets it end, by what the text of that and
# of the packages' lakefiles says. One that the text says too little of asks for nothing until then, and the same after it.
# waiting GLOBS [LEAN]: the workspace's lakefile, its library of the modules GLOBS; LEAN runs at the end of its evaluation.
waiting() {
  printf 'import Lake\nopen Lake DSL\n\npackage ws\n\nrequire dep from git "%s" @ "main"\n\n@[default_target]\nlean_lib Root where\n  globs := %s\n\n' "$work/dep" "$1"
  printf '#eval show IO Unit from do\n  IO.FS.writeFile "evaluating" ""\n  while !(← System.FilePath.pathExists "evaluated") do IO.sleep 20\n  %s\n' "${2:-pure ()}"
}
# evaluating PID: Lake evaluates the workspace's lakefile in the get PID, which makes the resolver ready first.
evaluating() { while [ ! -e evaluating ] && kill -0 "$1" 2> /dev/null; do sleep 0.1; done; }
# ahead LOG: a get whose lakefile ends once a pack was asked for, or after 20 s of it without one; the exit status is that of a get that asked early.
ahead() {
  local pid early=1
  rm -f evaluated evaluating; : > "$work/requests"
  leap cache get > "$1" 2>&1 & pid=$!
  evaluating "$pid"; at=$SECONDS
  for _ in $(seq 100); do
    if grep -q /packs/ "$work/requests"; then early=0; break; fi
    sleep 0.2
  done
  touch evaluated
  wait "$pid" || { cat "$1" >&2; fail "ahead: leap cache get failed"; }
  return $early
}
consumer ahead-none --none
waiting '(#[`Root].map .one)' > lakefile.lean
! ahead "$work/ahead-none.log" || fail "ahead: a get began to download by a lakefile whose text does not say its modules"
sort "$work/requests" > "$work/ahead-none.requests"
here_of() { (cd "$HOME/.cache/leap" && find artifacts index sets -type f | sort); }
here_of > "$work/ahead-none.files"
consumer ahead --none
waiting '#[`Root]' > lakefile.lean
ahead "$work/ahead.log" || { cat "$work/ahead.log" >&2; fail "ahead: a get did not begin to download before the lakefile was evaluated"; }
sort "$work/requests" | diff "$work/ahead-none.requests" - >&2 || fail "ahead: a get that began early asked for something else, or twice"
here_of | diff "$work/ahead-none.files" - >&2 || fail "ahead: a get that began early left something else"
prepared ahead "$work/ahead.log"
# With everything here, a get after a change to the lakefile asks for nothing.
waiting '#[`Root]' 'pure ()  -- again' > lakefile.lean; touch evaluated; : > "$work/requests"
leap cache get > "$work/ahead-again.log" 2>&1 || { cat "$work/ahead-again.log" >&2; fail "ahead: a second get failed"; }
[ ! -s "$work/requests" ] || { cat "$work/requests" "$work/ahead-again.log" >&2; fail "ahead: a get with everything here asked for something"; }
# The evaluation leaves another workspace than the text said: what began is let go, and the get brings what the workspace needs, alone.
consumer ahead-other --none
waiting '#[`Root]' 'IO.FS.writeFile "Root.lean" "import Base\n\ntheorem Root.one : Base.one = 1 := rfl\n"' > lakefile.lean
ahead "$work/ahead-other.log" || { cat "$work/ahead-other.log" >&2; fail "ahead: a get did not begin to download before the lakefile changed the workspace"; }
[ "$(sed -n 's/^downloaded \([a-z]*\) (.*/\1/p' "$work/ahead-other.log")" = base ] && [ "$(find "$HOME/.cache/leap/artifacts" -name '*.oleap' | wc -l)" -lt 10 ] && ends_in Base && ! ends_in Dep \
  || { cat "$work/ahead-other.log" >&2; fail "ahead: a get kept what the workspace does not need"; }
! grep -q "warning:\|stopped\|Downloading dep" "$work/ahead-other.log" || { cat "$work/ahead-other.log" >&2; fail "ahead: a get told of the download that it let go"; }
# The server never answers the first of the requests that began early, for a package of which the workspace turns out to need other
# modules: the get asks for those and does not wait for it.
consumer ahead-silent --none
waiting '#[`Root]' 'IO.FS.writeFile "Root.lean" "import Dep\nimport Base.More\n\ntheorem Root.one : Base.one = 1 := rfl\n"' > lakefile.lean
echo packs/ > "$work/requests.silent"
ahead "$work/ahead-silent.log" || { cat "$work/ahead-silent.log" >&2; fail "ahead: a get did not begin to download from a server that answers all but one request"; }
[ ! -e "$work/requests.silent" ] && [ $((SECONDS - at)) -lt 60 ] || { cat "$work/requests" "$work/ahead-silent.log" >&2; fail "ahead: a get waited for a request that it let go"; }
prepared ahead-silent "$work/ahead-silent.log"
tail -qn 200 "$HOME"/.cache/leap/sets/*/modules.txt | grep "^Base.More " > /dev/null || { cat "$work/ahead-silent.log" >&2; fail "ahead: a get lacks the module that its guess did not have"; }
# A lakefile that fails: the get ends with it, and says nothing of a download.
consumer ahead-failed --none
waiting '#[`Root]' 'throw <| IO.userError "no workspace"' > lakefile.lean
echo packs/ > "$work/requests.silent"
rm -f evaluated evaluating; : > "$work/requests"
leap cache get > "$work/ahead-failed.log" 2>&1 & pid=$!
evaluating "$pid"; at=$SECONDS
for _ in $(seq 100); do [ -e "$work/requests.silent" ] || break; sleep 0.2; done
touch evaluated
! wait "$pid" || { cat "$work/ahead-failed.log" >&2; fail "ahead: a get of a workspace whose lakefile fails succeeded"; }
[ ! -e "$work/requests.silent" ] && [ $((SECONDS - at)) -lt 60 ] && grep -q "no workspace" "$work/ahead-failed.log" && ! grep -q "Downloading\|stopped\|downloaded" "$work/ahead-failed.log" \
  || { cat "$work/requests" "$work/ahead-failed.log" >&2; fail "ahead: a get did not end with its lakefile's failure"; }
[ ! -e "$HOME/.cache/leap/downloads" ] || { find "$HOME/.cache/leap/downloads" >&2; fail "ahead: a get whose lakefile failed left something of its download"; }
# 1f. What the workspace has that the packages were not built with. A file of its own under a name that a package's module looks for changes
# nothing: a published build is taken as it was made, as stock's Lake takes one. A file of a package that was changed here leaves out the modules above it alone, and a get says so, again without a download; once the
# file is as it was, they are taken, and a build makes nothing of the packages.
consumer fits --none
mkdir docs; echo '@book{mine}' > docs/cites.bib
printf 'import Base.Cites\n\n#eval Base.cites\n' > Cited.lean
echo '-- changed' >> .lake/packages/base/Base/M2.lean
left_out() {
  grep -q "^warning: the leap cache: 2 of 6[0-9] modules of base don't fit this project .*/Base/M2.lean was changed here$" "$1" &&
    grep -q "^warning: the leap cache: 2 of 2 modules of dep don't fit this project .*/Base/M2.lean was changed here$" "$1" &&
    [ "$(grep -c "^warning: the leap cache" "$1")" = 2 ] || { cat "$1" >&2; fail "fits: $2"; }
}
leap cache get > "$work/fits.log" 2>&1 || { cat "$work/fits.log" >&2; fail "fits: leap cache get with a changed file failed"; }
left_out "$work/fits.log" "a get did not say which modules it left out and why"
: > "$work/requests"
leap cache get > "$work/fits-again.log" 2>&1 || { cat "$work/fits-again.log" >&2; fail "fits: a second get with a changed file failed"; }
left_out "$work/fits-again.log" "a second get did not say again what does not fit"
[ ! -s "$work/requests" ] || { cat "$work/requests" >&2; fail "fits: a second get downloaded again what does not fit"; }
git -C .lake/packages/base checkout -q Base/M2.lean
leap cache get > "$work/fits-restored.log" 2>&1 || { cat "$work/fits-restored.log" >&2; fail "fits: a get with the file as it was failed"; }
! grep -q "warning:" "$work/fits-restored.log" && ! grep -q "singles\|tar.zst" "$work/requests" || { cat "$work/fits-restored.log" "$work/requests" >&2; fail "fits: a get did not take what came before, now that it fits"; }
leap env lean Cited.lean > "$work/fits-cited.log" 2>&1 && grep -q '"missing"' "$work/fits-cited.log" || { cat "$work/fits-cited.log" >&2; fail "fits: a published module is not taken as it was made"; }
# The same package as the project itself, with the file: its module is built as it is there, and the other workspace keeps the published one.
cp -r .lake/packages/base "$work/base-own"; rm -rf "$work/base-own/.lake"
(cd "$work/base-own" && mkdir docs && echo mine > docs/cites.bib && printf 'import Base.Cites\n\n#eval Base.cites\n' > Cited.lean && leap build Base.Cites && leap env lean Cited.lean) > "$work/fits-own.log" 2>&1 \
  && grep -q '"there"' "$work/fits-own.log" || { cat "$work/fits-own.log" >&2; fail "fits: a package takes its own published build for another one"; }
leap env lean Cited.lean > "$work/fits-cited.log" 2>&1 && grep -q '"missing"' "$work/fits-cited.log" || { cat "$work/fits-cited.log" >&2; fail "fits: what is built elsewhere hides the published module"; }
stop
leap build Root > "$work/fits-build.log" 2>&1 || { cat "$work/fits-build.log" >&2; fail "fits: the build failed"; }
! grep -q "Building dependency set" "$work/fits-build.log" || { cat "$work/fits-build.log" >&2; fail "fits: the build made modules that the get had brought"; }
no_cache_failure "$work/fits-build.log"

# 2. No image, the server down: the kernel replays the dependencies' sections, whose modules build from source.
consumer noimage
find "$HOME/.cache/leap/snapshots" -maxdepth 1 -name '*image*' -exec rm -rf {} +
stop
leap build Root > "$work/noimage.log" 2>&1 || { cat "$work/noimage.log" >&2; fail "noimage: the build without the image failed with the server down"; }
rebuilt "$work/noimage.log" "\(Dep\|Base\)"
echo "deferred-tier: noimage: a source build made $(reproduced) evicted artifacts again"

# 3. A coverage gap: a second dependency, built here, after the downloaded one, the server down. What the downloaded one's build derived came
# with it, although no package holds them both, and the second one's module is replayed over its image: the first build, the next one, over the
# set of both, and the language server fetch nothing, build no downloaded module and write no image.
mkdir -p "$work/dep2"
printf 'import Lake\nopen Lake DSL\n\npackage dep2\n\nrequire dep from git "%s" @ "main"\n\ntarget gen : Unit := do\n  IO.FS.writeFile "%s" "gen"\n  return pure ()\n\nlean_lib Dep2 where\n  needs := #[gen]\n' "$work/dep" "$work/gen-ran" > "$work/dep2/lakefile.lean"
printf 'import Dep\n\ntheorem Dep2.val : Dep.val + 1 = 42 := rfl\n' > "$work/dep2/Dep2.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/dep2/"
git -C "$work/dep2" init -q -b main
git -C "$work/dep2" add -A
git -C "$work/dep2" -c user.name=t -c user.email=t@t commit -qm dep2
consumer gap
printf '\nrequire dep2 from git "%s" @ "main"\n' "$work/dep2" >> lakefile.lean
printf 'import Dep2\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > Root.lean
(exec -a lake "$leap" update) > "$work/gap-update.log" 2>&1 || { cat "$work/gap-update.log" >&2; fail "gap: lake update failed"; }
# The get again, in a home that has only the packages' files: their derived ones come for the workspace with both packages.
rm -rf "$HOME/.cache/leap/snapshots" "$HOME/.cache/leap/sets" "$HOME"/.cache/leap/downloads/*/*.derived
leap cache get > "$work/gap-get-again.log" 2>&1 || { cat "$work/gap-get-again.log" >&2; fail "gap: leap cache get failed"; }
ls "$HOME"/.cache/leap/snapshots/*-image-*/kernel.image > /dev/null 2>&1 || { cat "$work/gap-get-again.log" >&2; fail "gap: the get left no image of the downloaded package"; }
rm -rf .lake/leap/to-complete
stop
before=$(partial)
gap() {
  no_cache_failure "$work/$1.log"
  ! grep -q "building it from source\|Built \(Dep\|Base\)\b" "$work/$1.log" || { cat "$work/$1.log" >&2; fail "$1: a downloaded module was built"; }
  [ "$(partial)" = "$before" ] || { cat "$work/$1.log" >&2; fail "$1: $before artifacts partial before, $(partial) after"; }
}
n=$(images)
leap build Root > "$work/gap.log" 2>&1 || { cat "$work/gap.log" >&2; fail "gap: the build with a coverage gap failed with the server down"; }
gap gap
printf '\ntheorem Root.again : Dep.val = 41 := Root.val\n' >> Root.lean
leap build Root > "$work/gap-again.log" 2>&1 || { cat "$work/gap-again.log" >&2; fail "gap: the next build failed with the server down"; }
gap gap-again
# gap_editor NAME FILES EXPECTED: the language server on FILES (lsp.py), whose lines are EXPECTED alone, no error among them.
gap_editor() {
  LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" $2 > "$work/$1.log" 2>&1 || { cat "$work/$1.log" >&2; fail "$1: the language server failed with the server down"; }
  [ "$(grep '^[A-Za-z]*\.lean: ' "$work/$1.log" | sort)" = "$(sort <<< "$3")" ] || { cat "$work/$1.log" >&2; fail "$1: the language server showed something else than \`$3\`"; }
  gap "$1"
}
printf '\n#check Root.val\n' >> Root.lean
root_val='Root.lean: Root.val : Dep.val = 41'
gap_editor gap-editor Root.lean "$root_val"
[ "$(images)" = "$n" ] || fail "gap: $(images) images after builds with a package of one module more, not $n"
# After an edit of a package in the workspace's reach its module is replayed again.
mkdir "$work/few"
printf 'import Lake\nopen Lake DSL\n\npackage few\n\nlean_lib Few\n' > "$work/few/lakefile.lean"
printf 'import Dep\n\ntheorem Few.val : Dep.val = 41 := rfl\n' > "$work/few/Few.lean"
# A package of many modules more: an image of them all is written once, by the first build or the next one.
mkdir -p "$work/many/Many"
printf 'import Lake\nopen Lake DSL\n\npackage many\n\nlean_lib Many\n' > "$work/many/lakefile.lean"
for i in $(seq 20); do
  printf 'import Dep\n\ntheorem Many.val%s : Dep.val = 41 := rfl\n' "$i" > "$work/many/Many/M$i.lean"
  printf 'import Many.M%s\n' "$i"
done > "$work/many/Many.lean"
for p in few many; do
  cp "$repo/bench/leap-build/root/lean-toolchain" "$work/$p/"
  printf '\nrequire %s from "%s"\n' "$p" "$work/$p" >> lakefile.lean
  (exec -a lake "$leap" update) > "$work/gap-$p-update.log" 2>&1 || { cat "$work/gap-$p-update.log" >&2; fail "gap: lake update with $p failed"; }
  sed -i "1i import ${p^}" Root.lean
  for i in 1 2 3; do
    [ $p-$i != few-2 ] || printf '\ntheorem Few.again : Dep.val = 41 := Few.val\n' >> "$work/few/Few.lean"
    printf '\ntheorem Root.%s%s : Dep.val = 41 := rfl\n' "$p" "$i" >> Root.lean
    leap build Root > "$work/gap-$p$i.log" 2>&1 || { cat "$work/gap-$p$i.log" >&2; fail "gap: build $i with the package $p failed with the server down"; }
    # One build starts while what the one before started apart from it still runs, the others after it.
    [ $i = 1 ] || settle
    gap "gap-$p$i"
  done
  gap_editor "gap-$p-editor" Root.lean "$root_val"
  [ $p = few ] || n=$((n + 1))
  [ "$(images)" = "$n" ] || { cat "$work/gap-$p"?.log >&2; fail "gap: $(images) images after the builds with the package $p, not $n"; }
done
# What a build leaves ready for the next one is made without the project's jobs: here one of a default library that the build is not asked for.
settle
printf '\ntarget side : Unit := do\n  IO.FS.writeFile "%s" "side"\n  return pure ()\n\n@[default_target]\nlean_lib Side where\n  needs := #[side]\n' "$work/side-ran" >> lakefile.lean
printf 'theorem Side.one : 1 + 1 = 2 := rfl\n' > Side.lean
leap build Side > "$work/gap-side.log" 2>&1 || { cat "$work/gap-side.log" >&2; fail "gap: the build of a library with a job failed"; }
[ -e "$work/side-ran" ] || fail "gap: the build did not run the library's job"
settle
rm -f "$work/side-ran" .lake/leap/ready.pid
printf '\ntheorem Few.third : Dep.val = 41 := Few.val\n' >> "$work/few/Few.lean"
leap build Root > "$work/gap-ready.log" 2>&1 || { cat "$work/gap-ready.log" >&2; fail "gap: the build after another edit of a package failed"; }
[ -e .lake/leap/ready.pid ] || { cat "$work/gap-ready.log" >&2; fail "gap: the build of a new dependency set left nothing to make ready"; }
settle
plan_of Root
[ ! -e "$work/side-ran" ] || { cat .lake/leap/ready.log >&2; fail "gap: a job of a library that was not asked for ran after the build"; }
# The image of them all has modules that the workspace now has none of (Many's own) or has as its own (Many): the language server serves files over it,
# and then, over what these share, one that imports the module of its own; a build does, too.
settle
sed -i '/^require \(few\|many\) /d' lakefile.lean
printf '\nlean_lib Many\nlean_lib User\nlean_lib Mine\nlean_lib Other\n' >> lakefile.lean
(exec -a lake "$leap" update) > "$work/gap-own-update.log" 2>&1 || { cat "$work/gap-own-update.log" >&2; fail "gap: lake update without the packages failed"; }
printf 'import Dep2\n\ntheorem Root.val : Dep.val = 41 := rfl\n\n#check Root.val\n' > Root.lean
printf 'import Dep\n\ntheorem Many.own : Dep.val = 41 := rfl\n' > Many.lean
printf 'import Dep2\nimport Many\n\n#check Many.own\n' > User.lean
printf 'import Dep2\n\ntheorem Mine.own : Dep.val = 41 := rfl\n' > Mine.lean
printf 'import Dep2\nimport Mine\n\n#check Mine.own\n' > Other.lean
# A workspace that has no builds of them yet, as a fresh clone.
rm -rf .lake/leap
LEAP_LOG_STARTUP=1 gap_editor gap-own-editor "Root.lean Other.lean -- User.lean" "Other.lean: Mine.own : Dep.val = 41
$root_val
User.lean: Many.own : Dep.val = 41"
grep -q "kernel of its own" "$work/gap-own-editor.log" || { cat "$work/gap-own-editor.log" >&2; fail "gap: the language server served the file with the shared kernel"; }
gap_editor gap-own-editor-again User.lean "User.lean: Many.own : Dep.val = 41"
leap build User > "$work/gap-own.log" 2>&1 || { cat "$work/gap-own.log" >&2; fail "gap: the build with a module of the workspace's own failed"; }
gap gap-own
# A project of as many modules as an image of these needs builds over another set's image, too. The image of its dependencies' own is made
# apart from the builds, but not while that would need a download (section 8a).
settle
mkdir Own
printf '\nlean_lib Own\n' >> lakefile.lean
for i in $(seq 16); do
  printf 'import Dep2\n\ntheorem Own.val%s : Dep.val = 41 := rfl\n' "$i" > "Own/M$i.lean"
  printf 'import Own.M%s\n' "$i"
done > Own.lean
n=$(images)
for i in 1 2 3; do
  printf '\ntheorem Own.again%s : Dep.val = 41 := rfl\n' "$i" >> Own.lean
  leap build Own > "$work/gap-large$i.log" 2>&1 || { cat "$work/gap-large$i.log" >&2; fail "gap: build $i of a project of many modules failed with the server down"; }
  settle
  gap "gap-large$i"
done
[ "$(images)" = "$n" ] || { cat "$work/gap-large"?.log >&2; fail "gap: $(images) images after the builds of a project of many modules, not $n"; }
# After many edits of a package that such a project takes, each of which leaves a snapshot and an image of the new set, the cache still has the
# downloaded package's image, which each is made from.
printf '\nrequire few from "%s"\n' "$work/few" >> lakefile.lean
(exec -a lake "$leap" update) > "$work/gap-edits-update.log" 2>&1 || { cat "$work/gap-edits-update.log" >&2; fail "gap: lake update with the package again failed"; }
sed -i '1i import Few' Own.lean
for i in 1 2 3 4 5 6; do
  printf '\ntheorem Few.edit%s : Dep.val = 41 := Few.val\n' "$i" >> "$work/few/Few.lean"
  leap build Own > "$work/gap-edits$i.log" 2>&1 || { cat "$work/gap-edits$i.log" >&2; fail "gap: the build after edit $i of a package failed with the server down"; }
  settle
  gap "gap-edits$i"
done

# 3'. A project of many modules over the downloaded package alone, whose home cache has become read-only: builds after edits of its root file take
# the dependencies' image from there, fetch nothing and build no downloaded module.
consumer home
rm -rf .lake/leap/to-complete
stop
mkdir Own
printf '\nlean_lib Own\n' >> lakefile.lean
for i in $(seq 16); do
  printf 'import Dep\n\ntheorem Own.val%s : Dep.val = 41 := rfl\n' "$i" > "Own/M$i.lean"
  printf 'import Own.M%s\n' "$i"
done > Own.lean
before=$(partial)
leap build Own > "$work/home.log" 2>&1 || { cat "$work/home.log" >&2; fail "home: the first build failed with the server down"; }
settle
gap home
for i in 1 2 3; do
  printf '\ntheorem Own.again%s : Dep.val = 41 := rfl\n' "$i" >> Own.lean
  cache_writable a-w
  leap build Own > "$work/home$i.log" 2>&1 && ok=1 || ok=
  settle
  cache_writable u+w
  [ -n "$ok" ] || { cat "$work/home$i.log" >&2; fail "home: build $i with a read-only home cache failed with the server down"; }
  gap "home$i"
done

# 3a. A library's file that imports the downloaded package alone, while another of its modules imports one that the leap cache lacks: `leap env
# lean` and `leap lean` check it, build no module of that package and run no job of its library, which `leap lean` does not when the package
# is built either.
consumer gap-file
printf '\nrequire dep2 from git "%s" @ "main"\n' "$work/dep2" >> lakefile.lean
mkdir Root
printf 'import Dep2\nimport Root.Plain\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > Root.lean
printf 'import Dep\n\n#check Dep.thm\n' > Root/Plain.lean
(exec -a lake "$leap" update) > "$work/gap-file-update.log" 2>&1 || { cat "$work/gap-file-update.log" >&2; fail "gap-file: lake update failed"; }
leap cache get > "$work/gap-file-get-again.log" 2>&1 || { cat "$work/gap-file-get-again.log" >&2; fail "gap-file: leap cache get failed"; }
stop
# The build before, and the get, which makes the native parts that modules' keys depend on, run the job.
rm -f "$work/gen-ran"
for how in "env lean" lean; do
  leap $how Root/Plain.lean > "$work/gap-file.log" 2>&1 || { cat "$work/gap-file.log" >&2; fail "gap-file: leap $how failed"; }
  no_cache_failure "$work/gap-file.log"
  grep -q "Dep.thm : Dep.val + 1 = 42" "$work/gap-file.log" || { cat "$work/gap-file.log" >&2; fail "gap-file: leap $how printed something else"; }
  ! grep -qra "Dep2" .lake/leap/build/artifacts "$HOME/.cache/leap/artifacts" || fail "gap-file: leap $how built a module of a package that the file does not import"
  [ ! -e "$work/gen-ran" ] || fail "gap-file: leap $how ran a job of a library that the file does not import"
done
serve
leap build Root > "$work/gap-file-build.log" 2>&1 || { cat "$work/gap-file-build.log" >&2; fail "gap-file: the build failed"; }
[ -e "$work/gen-ran" ] || fail "gap-file: the build did not run the library's job"
rm "$work/gen-ran"
leap lean Root/Plain.lean > "$work/gap-file-built.log" 2>&1 || { cat "$work/gap-file-built.log" >&2; fail "gap-file: leap lean failed over the build"; }
[ ! -e "$work/gen-ran" ] || fail "gap-file: leap lean ran a job of a built library that the file does not import"

# 3b. `get --full` before the first build, with a coverage gap and an unrelated record: the downloaded artifacts
# complete, no set holds a link of their prefixes, and the build needs the server no more. Under --offline or
# --no-cache, `cache get` is refused.
consumer full
printf '\nrequire dep2 from git "%s" @ "main"\n' "$work/dep2" >> lakefile.lean
printf 'import Dep2\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > Root.lean
(exec -a lake "$leap" update) > "$work/full-update.log" 2>&1 || { cat "$work/full-update.log" >&2; fail "full: lake update failed"; }
printf '{"cut":5,"prefix":"","suffix":"","deferred":{"url":"http://127.0.0.1:1/stale","frameAt":0,"frame":1,"offset":0,"len":1},"coldExts":null}' \
  > "$HOME/.cache/leap/partial/$(printf '%064d' 0).json"
for flag in --offline --no-cache; do
  ! leap $flag cache get --full > "$work/full$flag.log" 2>&1 || fail "full: leap $flag cache get --full did not fail"
  grep -q "forbid" "$work/full$flag.log" || { cat "$work/full$flag.log" >&2; fail "full: leap $flag cache get --full is no usage error"; }
done
# The set that the consumer's own get made is of the prefixes, as those are whose builds a completion comes after.
rm -rf "$HOME/.cache/leap/sets"
leap cache get --full > "$work/full.log" 2>&1 || { cat "$work/full.log" >&2; fail "full: leap cache get --full failed"; }
[ "$(partial)" = 0 ] || fail "full: $(partial) artifacts still partial after --full"
[ "$(set_links_partial)" = 0 ] || fail "full: a dependency set links a prefix after --full"
stop
leap build Root > "$work/full-build.log" 2>&1 || { cat "$work/full-build.log" >&2; fail "full: the build after --full failed with the server down"; }
[ "$(set_links_partial)" = 0 ] || fail "full: a dependency set links a prefix after the build"
no_cache_failure "$work/full-build.log"

# 3b'. `get --full` from nothing: also the package that the workspace imports nothing of comes, the set it leaves ready is of the whole artifacts, and
# a build reading the proof needs no server.
brings='dep base extra' consumer fresh-full --full
[ "$(partial)" = 0 ] || fail "fresh-full: $(partial) artifacts still partial after --full"
ls "$HOME/.cache/leap/sets/"*/modules.txt > /dev/null 2>&1 || fail "fresh-full: the get left no dependency set"
[ "$(set_links_partial)" = 0 ] || fail "fresh-full: the set links a prefix after --full"
stop
leap build --offline Proof > "$work/fresh-full-build.log" 2>&1 || { cat "$work/fresh-full-build.log" >&2; fail "fresh-full: the build reading a proof failed offline"; }
no_cache_failure "$work/fresh-full-build.log"

# 3b''. `get --full` in a workspace that imports a part of a package, after a get of that part: every module of every package comes, whole, so that
# a file with any of their imports needs the server no more.
printf 'import Dep.Basic\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > "$work/producer-ws/Root.lean"
consumer part-full
cp "$work/ws/Root.lean" "$work/producer-ws/Root.lean"
grep -q "^downloaded dep (1 modules" "$work/part-full-get.log" || { cat "$work/part-full-get.log" >&2; fail "part-full: the get did not bring one module of dep"; }
# Packs that the manifests name and the server does not give: --full says of which packages it did not get everything, though all that the workspace
# imports is here. With the packs back, it gets them.
mkdir "$work/held"
packs=$(cd "$work/served" && find . -name '*.tar.zst')
for f in $packs; do mkdir -p "$work/held/${f%/*}"; mv "$work/served/$f" "$work/held/$f"; done
! leap cache get --full > "$work/part-full-failed.log" 2>&1 && grep -q "^error: not everything came from the leap cache: .* for .*dep" "$work/part-full-failed.log" \
  || { cat "$work/part-full-failed.log" >&2; fail "part-full: --full did not fail without the packs"; }
for f in $packs; do mv "$work/held/$f" "$work/served/$f"; done
rm -r "$work/held"
leap cache get --full > "$work/part-full.log" 2>&1 || { cat "$work/part-full.log" >&2; fail "part-full: leap cache get --full failed"; }
grep -q "^downloaded dep (2 modules" "$work/part-full.log" || { cat "$work/part-full.log" >&2; fail "part-full: --full did not bring all of dep"; }
[ "$(partial)" = 0 ] || fail "part-full: $(partial) artifacts still partial after --full"
stop
printf 'import Dep\n\n#print Dep.thm\n' > Scratch.lean
leap env lean Scratch.lean > "$work/part-full-lean.log" 2>&1 && grep -q "theorem Dep.thm" "$work/part-full-lean.log" || { cat "$work/part-full-lean.log" >&2; fail "part-full: lean failed on a file with other imports after --full"; }
no_cache_failure "$work/part-full-lean.log"

# 3c. `get --full` after a get that admitted the archive and ended before its marker: the cache's hits are completed,
# and a build reading the proof then needs no server, though the set that the first get left links the prefixes.
consumer interrupted
markers=$(find "$HOME/.cache/leap/downloads" -mindepth 2 -type f -regextype egrep -regex '.*/[0-9.]+/[0-9a-f]{64}')
[ -n "$markers" ] || fail "interrupted: the get left no marker"
rm $markers
leap cache get --full > "$work/interrupted.log" 2>&1 || { cat "$work/interrupted.log" >&2; fail "interrupted: leap cache get --full failed"; }
[ "$(partial)" = 0 ] || { cat "$work/interrupted.log" >&2; fail "interrupted: $(partial) artifacts still partial after --full"; }
stop
leap build --offline Proof > "$work/interrupted-build.log" 2>&1 || { cat "$work/interrupted-build.log" >&2; fail "interrupted: the build reading a proof failed offline after --full"; }
no_cache_failure "$work/interrupted-build.log"

# 4. A proof read with the server up, which completes the artifact: the online build's messages.
consumer proof-up
leap build Proof > "$work/proof-up.log" 2>&1 || { cat "$work/proof-up.log" >&2; fail "proof: the build reading a proof failed with the server up"; }
no_cache_failure "$work/proof-up.log"
[ -n "$(messages "$work/proof-up.log" Proof.lean)" ] || { cat "$work/proof-up.log" >&2; fail "proof: the online build printed no message of Proof.lean"; }

# 4b. The proof read with the server down, serving corrupt suffixes, under --offline and under --no-cache (no request
# reaching the server): the module builds from source, with the online build's messages, no stand-in, and the build
# succeeds.
requests() { wc -l < "$work/requests"; }
for how in down corrupt --offline --no-cache; do
  consumer "proof$how"
  flag=
  case $how in
    down) stop ;;
    corrupt) serve corrupt ;;
    *) flag=$how ;;
  esac
  before=$(requests)
  leap build $flag Proof > "$work/proof$how.log" 2>&1 || { cat "$work/proof$how.log" >&2; fail "proof $how: the build reading a proof failed"; }
  rebuilt "$work/proof$how.log" "Dep"
  same_messages "$work/proof$how.log" "$work/proof-up.log" Proof.lean
  ! grep -q "stand-in" "$work/proof$how.log" || { cat "$work/proof$how.log" >&2; fail "proof $how: a stand-in for the module"; }
  [ -z "$flag" ] || [ "$(requests)" = "$before" ] || fail "proof $how: the build sent $(( $(requests) - before )) requests to the server"
  echo "deferred-tier: proof $how: a source build made $(reproduced) evicted artifacts again"
done

# 5. A definition compiled against a dependency's, which reads its cold entries: online, then with the server down.
consumer compiled-up
leap build Compiled > "$work/compiled-up.log" 2>&1 || { cat "$work/compiled-up.log" >&2; fail "compiled: the build failed with the server up"; }
no_cache_failure "$work/compiled-up.log"
consumer compiled-down
stop
leap build Compiled > "$work/compiled-down.log" 2>&1 || { cat "$work/compiled-down.log" >&2; fail "compiled: the build failed with the server down"; }
rebuilt "$work/compiled-down.log" "Dep"
same_messages "$work/compiled-down.log" "$work/compiled-up.log" Compiled.lean

# 6. The language server: the proof with the server up, then down, beside a file that needs no deferred part: the
# same messages, no cache failure, and none of the other file.
consumer editor
serve
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Proof.lean > "$work/editor-up.log" 2>&1 || { cat "$work/editor-up.log" >&2; fail "editor: the language server failed with the server up"; }
consumer editor-down
stop
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Proof.lean Root.lean > "$work/editor-down.log" 2>&1 || { cat "$work/editor-down.log" >&2; fail "editor: the language server failed with the server down"; }
rebuilt "$work/editor-down.log" "Dep"
! grep -q "^Root.lean: " "$work/editor-down.log" || { cat "$work/editor-down.log" >&2; fail "editor: messages of Root.lean"; }
grep "^Proof.lean: " "$work/editor-up.log" > "$work/editor-up-proof.log" || true
grep "^Proof.lean: " "$work/editor-down.log" > "$work/editor-down-proof.log" || true
[ -s "$work/editor-up-proof.log" ] || { cat "$work/editor-up.log" >&2; fail "editor: no message of Proof.lean online"; }
diff "$work/editor-down-proof.log" "$work/editor-up-proof.log" >&2 || fail "editor: other messages of Proof.lean with the server down than online"

# 6b. A hover shows its constant's documentation, a cold entry of its module: of the modules that the file imports, that completes this one
# alone. Opening the file the first time downloads them, as the workspace imports neither, and writes the kernel image of its imports, which
# completes them: they are cut back to their first parts for the hover. Nothing completes them in the background, as the request for it that
# each download leaves is taken away.
consumer editor-hover
rm -r .lake/leap/to-complete
printf 'module\n\nimport Base.Above\n\n#check Base.above\n' > Hover.lean
got=$(partial)
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Hover.lean > "$work/editor-open.log" 2>&1 || { cat "$work/editor-open.log" >&2; fail "editor-hover: the language server failed on opening the file"; }
settle
rm -rf .lake/leap/to-complete
python3 - "$HOME/.cache/leap" <<'PY'
import json, os, sys
cache = sys.argv[1]
for f in os.listdir(os.path.join(cache, 'partial')):
    if f.endswith('.json'):
        os.truncate(os.path.join(cache, 'artifacts', f[:-5] + '.oleap'), json.load(open(os.path.join(cache, 'partial', f)))['cut'])
PY
before=$(partial)
[ "$before" = $((got + 2)) ] || { cat "$work/editor-open.log" >&2; fail "editor-hover: opening the file left $before artifacts for $got, not the two it imports more"; }
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Hover.lean > "$work/editor-open.log" 2>&1 || { cat "$work/editor-open.log" >&2; fail "editor-hover: the language server failed on opening the file again"; }
[ "$(partial)" = "$before" ] || fail "editor-hover: opening the file again completed artifacts ($before partial before, $(partial) after)"
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Hover.lean@Base.above > "$work/editor-hover.log" 2>&1 || { cat "$work/editor-hover.log" >&2; fail "editor-hover: the language server failed"; }
grep -q "^Hover.lean: hover: .*The one above\." "$work/editor-hover.log" || { cat "$work/editor-hover.log" >&2; fail "editor-hover: no documentation of Base.above"; }
[ "$(partial)" = $((before - 1)) ] || fail "editor-hover: $before artifacts partial before, $(partial) after, not one fewer"

# 7. The language server's template loads a partial set without its kernel image, with the server down: the
# dependencies' modules build from source, and the file reports no cache failure.
consumer editor-noimage
find "$HOME/.cache/leap/snapshots" -maxdepth 1 -name '*image*' -exec rm -rf {} +
stop
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Root.lean > "$work/editor-noimage.log" 2>&1 || { cat "$work/editor-noimage.log" >&2; fail "editor-noimage: the language server failed"; }
rebuilt "$work/editor-noimage.log" "\(Dep\|Base\)"
! grep -q "^Root.lean: " "$work/editor-noimage.log" || { cat "$work/editor-noimage.log" >&2; fail "editor-noimage: messages of Root.lean"; }

# 8. Background completion: a build that succeeds online starts `leap cache complete`, which completes the downloaded
# artifacts after it; a later build reading a proof then needs no server, and builds nothing from source.
consumer background
leap build Root > "$work/background.log" 2>&1 || { cat "$work/background.log" >&2; fail "background: the build failed"; }
settle
[ "$(partial)" = 0 ] || { cat .lake/leap/completion.log >&2; fail "background: $(partial) artifacts still partial after the background completion"; }
! ls .lake/leap/to-complete/* > /dev/null 2>&1 || { cat .lake/leap/completion.log >&2; fail "background: the completion is still pending"; }
stop
leap build --offline Proof > "$work/background-offline.log" 2>&1 || { cat "$work/background-offline.log" >&2; fail "background: the offline build reading a proof failed"; }
no_cache_failure "$work/background-offline.log"
! grep -q "building it from source" "$work/background-offline.log" || { cat "$work/background-offline.log" >&2; fail "background: the offline build evicted an artifact"; }
# own_library: a library of the workspace that is no default target, of as many modules as an image of the dependencies' set needs, over a part of Dep.
own_library() {
  local i
  mkdir Own
  printf '\nlean_lib Own\n' >> lakefile.lean
  for i in $(seq 16); do
    printf 'import Dep.Basic\n\ntheorem Own.val%s : Dep.val = 41 := rfl\n' "$i" > "Own/M$i.lean"
    printf 'import Own.M%s\n' "$i"
  done > Own.lean
}
# 8a. A project of as many modules as an image of these needs, over a part of the package: once the downloaded artifacts are whole, a build over
# the package's image leaves the image of the dependencies' own set to be made apart from it, once, with no request, though the set was made of
# the prefixes; the builds after it, also those after an edit of the root file alone, are over that image.
printf 'import Dep.Basic\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > "$work/producer-ws/Root.lean"
consumer own-image
cp "$work/ws/Root.lean" "$work/producer-ws/Root.lean"
own_library
n=$(images)
leap build Own > "$work/own-image.log" 2>&1 || { cat "$work/own-image.log" >&2; fail "own-image: the first build failed"; }
settle
plan_of Own
[ "$(partial)" = 0 ] || fail "own-image: $(partial) artifacts still partial after the background completion"
[ "$(set_links_partial)" -gt 0 ] || fail "own-image: the dependency set links no prefix, which the image is to be made from"
stop
for i in 1 2 3; do
  printf '\ntheorem Own.again%s : Dep.val = 41 := rfl\n' "$i" >> Own.lean
  rm -f .lake/leap/ready.pid
  leap build Own > "$work/own-image$i.log" 2>&1 || { cat "$work/own-image$i.log" >&2; fail "own-image: build $i failed with the server down"; }
  if [ $i = 1 ]; then
    # What makes the image, ended before it has: the next build starts it again.
    kill -9 -- "-$(cat .lake/leap/ready.pid)" || fail "own-image: the first build over the set started nothing to make the image"
    settle
    [ "$(images)" = "$n" ] || fail "own-image: the image was made before its maker was ended"
  fi
  settle
  plan_of Own
  no_cache_failure "$work/own-image$i.log"
  ! grep -q "building it from source\|Built \(Dep\|Base\)\b" "$work/own-image$i.log" || { cat "$work/own-image$i.log" >&2; fail "own-image: build $i built a downloaded module"; }
done
[ "$(images)" = $((n + 1)) ] || { cat "$work/own-image"?.log .lake/leap/ready.log >&2; fail "own-image: $(images) images after the builds, not $((n + 1))"; }

# The same build in a fresh home, which downloads the packages itself, with the modules that the workspace doesn't import: their plan isn't the build's.
consumer own-download --none
own_library
leap build Own > "$work/own-download.log" 2>&1 || { cat "$work/own-download.log" >&2; fail "own-download: the build failed"; }
plan_of Own
grep -q "^downloaded dep " "$work/own-download.log" || { cat "$work/own-download.log" >&2; fail "own-download: the build did not download the package"; }
settle
plan_of Own

# 8b. A module of a dependency that the workspace did not import at the get: a build that comes to import it downloads it alone; without the
# server, or with a home that cannot be written, it builds that module and no other of the dependencies' from source.
for how in up down written; do
  consumer "later-$how"
  leap build Root > "$work/before.log" 2>&1 || { cat "$work/before.log" >&2; fail "later: the build before the import failed"; }
  settle
  [ $how = up ] || stop
  printf 'import Dep\nimport Base.More\n\ntheorem Later.more : Base.one + 1 = 2 := Base.more\n' > Later.lean
  printf '\nlean_lib Later\n' >> lakefile.lean
  [ $how != written ] || cache_writable a-w
  leap build Later > "$work/later.log" 2>&1 && ok=1 || ok=
  cache_writable u+w
  built=$(grep -o "Built \(Dep\|Base\)[A-Za-z0-9.]*" "$work/later.log" || true)
  [ -n "$ok" ] && grep -q "Built Later" "$work/later.log" && [ "$built" = "$([ $how = up ] || echo "Built Base.More")" ] \
    || { cat "$work/later.log" >&2; fail "later: the build did not get the module alone ($how)"; }
  # It says why, and what to do, in the line that the editor shows too.
  [ $how != down ] || grep -q "^Building dependency set (1 module: base; .* from source, as the leap cache can't be reached (with a connection, .leap cache get. downloads them)" "$work/later.log" \
    || { cat "$work/later.log" >&2; fail "later: the build did not say why it makes the module from source"; }
  [ $how != up ] || grep -q "^downloaded base (1 modules" "$work/later.log" || { cat "$work/later.log" >&2; fail "later: the module was not downloaded alone"; }
done

# The same when nothing else is asked of the leap cache: a build does not say that what it can't reach is not there.
printf 'import Base\n\ntheorem Root.one : Base.one = 1 := rfl\n' > "$work/producer-ws/Root.lean"
brings=base consumer later-alone
cp "$work/ws/Root.lean" "$work/producer-ws/Root.lean"
stop
printf 'import Base\nimport Base.More\n\ntheorem Root.more : Base.one + 1 = 2 := Base.more\n' > Root.lean
leap build Root > "$work/later-alone.log" 2>&1 || { cat "$work/later-alone.log" >&2; fail "later-alone: the build failed with the server down"; }
grep -q "^warning: the leap cache can't be reached: curl: (7)" "$work/later-alone.log" && ! grep -q "not in the leap cache" "$work/later-alone.log" \
  || { cat "$work/later-alone.log" >&2; fail "later-alone: the build said something else than that the leap cache can't be reached"; }

# 8c. Two packages with a module of one name: one has an executable of the root Main, and the other, whose archive the server lacks, a
# library Main with a native library that does not build. For a workspace that imports nothing yet the first comes whole, its own Main with it,
# and the second's is left alone.
pair=$work/pair
before_pair=$HOME
mkdir -p "$pair/pone" "$pair/qtwo" "$pair/ws"
printf 'import Lake\nopen Lake DSL\n\npackage pone\n\n@[default_target]\nlean_lib Pone\n\n@[default_target]\nlean_exe pone where\n  root := `Main\n' > "$pair/pone/lakefile.lean"
printf 'def Pone.one : Nat := 1\n' > "$pair/pone/Pone.lean"
printf 'import Pone\n\ndef main : IO Unit := IO.println Pone.one\n' > "$pair/pone/Main.lean"
printf 'import Lake\nopen Lake DSL\n\npackage qtwo\n\n@[default_target]\nlean_lib Main\n\nextern_lib qnative pkg := do\n  if ← System.FilePath.pathExists "%s" then error "qnative does not build"\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib "qnative") #[]\n' "$pair/broken" > "$pair/qtwo/lakefile.lean"
printf 'def Qtwo.two : Nat := 2\n' > "$pair/qtwo/Main.lean"
for p in pone qtwo; do
  cp "$repo/bench/leap-build/root/lean-toolchain" "$pair/$p/"
  git -C "$pair/$p" init -q -b main
  git -C "$pair/$p" add -A
  git -C "$pair/$p" -c user.name=t -c user.email=t@t commit -qm $p
done
cp "$repo/bench/leap-build/root/lean-toolchain" "$pair/ws/"
printf 'import Lake\nopen Lake DSL\n\npackage pair\n\nrequire pone from git "%s" @ "main"\nrequire qtwo from git "%s" @ "main"\n\n@[default_target]\nlean_lib Root\n' "$pair/pone" "$pair/qtwo" > "$pair/ws/lakefile.lean"
printf 'import Pone\n\ntheorem Root.one : Pone.one = 1 := rfl\n' > "$pair/ws/Root.lean"
export HOME=$pair/producer
home "$HOME"
cp -r "$pair/ws" "$pair/producer-ws"
cd "$pair/producer-ws"
(exec -a lake "$leap" update) > "$work/pair-update.log" 2>&1 || { cat "$work/pair-update.log" >&2; fail "pair: lake update failed"; }
{ leap build @pone --no-cache && leap build Root --no-cache && leap cache pack "$work/served" pone; } > "$work/pair-pack.log" 2>&1 || { cat "$work/pair-pack.log" >&2; fail "pair: building and packing pone failed"; }
grep -q "^packed pone (2 modules" "$work/pair-pack.log" || { cat "$work/pair-pack.log" >&2; fail "pair: pone's archive does not hold its two modules"; }
touch "$pair/broken"
export HOME=$pair/home
home "$HOME"
cp -r "$pair/ws" "$pair/consumer-ws"
cd "$pair/consumer-ws"
cp "$pair/producer-ws/lake-manifest.json" .
serve
printf 'def Root.none : Nat := 0\n' > Root.lean
leap cache get > "$work/pair-get.log" 2>&1 || { cat "$work/pair-get.log" >&2; fail "pair: leap cache get failed"; }
cp "$pair/ws/Root.lean" Root.lean
grep -q "^downloaded pone (2 modules" "$work/pair-get.log" && ! grep -q "warning: the leap cache\|qnative" "$work/pair-get.log" || { cat "$work/pair-get.log" >&2; fail "pair: pone did not come whole, or with a warning"; }
leap build Root > "$work/pair-build.log" 2>&1 || { cat "$work/pair-build.log" >&2; fail "pair: the build failed"; }
grep -q "Built Root" "$work/pair-build.log" && ! grep -q "Built \(Pone\|Main\)" "$work/pair-build.log" || { cat "$work/pair-build.log" >&2; fail "pair: the build made a module of pone's again"; }
settle
# A package with two modules of one name: its default library's, and the root of an executable that no default target builds, which imports
# a library whose own target fails. The name alone means the executable's to Lake; the archive has the library's. A plan of Lake's for the
# name, kept from before, is not the archive's either.
mkdir -p "$pair/rthree/tool" "$pair/ws3"
printf 'import Lake\nopen Lake DSL\n\npackage rthree\n\n@[default_target]\nlean_lib Rthree where\n  roots := #[`Rthree, `Main]\n\nlean_exe tool where\n  srcDir := "tool"\n  root := `Main\n\ntarget other pkg : Unit := do\n  if ← System.FilePath.pathExists "%s" then error "other does not build"\n  return pure ()\n\nlean_lib Other where\n  needs := #[other]\n' "$pair/broken" > "$pair/rthree/lakefile.lean"
printf 'def Rthree.three : Nat := 3\n' > "$pair/rthree/Rthree.lean"
printf 'import Rthree\n\ntheorem Rthree.is : Rthree.three = 3 := rfl\n' > "$pair/rthree/Main.lean"
printf 'def Other.four : Nat := 4\n' > "$pair/rthree/Other.lean"
printf 'import Other\n\ndef main : IO Unit := IO.println Other.four\n' > "$pair/rthree/tool/Main.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$pair/rthree/"
git -C "$pair/rthree" init -q -b main
git -C "$pair/rthree" add -A
git -C "$pair/rthree" -c user.name=t -c user.email=t@t commit -qm rthree
cp "$repo/bench/leap-build/root/lean-toolchain" "$pair/ws3/"
printf 'import Lake\nopen Lake DSL\n\npackage three\n\nrequire rthree from git "%s" @ "main"\n\n@[default_target]\nlean_lib Root\n' "$pair/rthree" > "$pair/ws3/lakefile.lean"
printf 'import Rthree\n\ntheorem Root.three : Rthree.three = 3 := rfl\n' > "$pair/ws3/Root.lean"
export HOME=$pair/producer
cp -r "$pair/ws3" "$pair/producer-ws3"
cd "$pair/producer-ws3"
rm "$pair/broken"
(exec -a lake "$leap" update) > "$work/three-update.log" 2>&1 || { cat "$work/three-update.log" >&2; fail "three: lake update failed"; }
{ leap build @rthree --no-cache && leap build Root --no-cache && leap cache pack "$work/served" rthree; } > "$work/three-pack.log" 2>&1 || { cat "$work/three-pack.log" >&2; fail "three: building and packing rthree failed"; }
grep -q "^packed rthree (2 modules" "$work/three-pack.log" || { cat "$work/three-pack.log" >&2; fail "three: rthree's archive does not hold its library's two modules"; }
for plan in cold warm; do
  export HOME=$pair/home-$plan
  home "$HOME"
  cp -r "$pair/ws3" "$pair/three-$plan"
  cd "$pair/three-$plan"
  cp "$pair/producer-ws3/lake-manifest.json" .
  rm -f "$pair/broken"
  if [ $plan = warm ]; then
    leap build --no-cache @rthree/+Main > "$work/three-warm.log" 2>&1 || { cat "$work/three-warm.log" >&2; fail "three: the build of the name failed"; }
    grep -q "Built Other" "$work/three-warm.log" || { cat "$work/three-warm.log" >&2; fail "three: the name did not mean the executable's root to Lake"; }
    rm -rf "$HOME/.cache/leap/index"
  fi
  touch "$pair/broken"
  printf 'def Root.none : Nat := 0\n' > Root.lean
  leap cache get > "$work/three-get.log" 2>&1 || { cat "$work/three-get.log" >&2; fail "three: leap cache get failed ($plan)"; }
  grep -q "^downloaded rthree (2 modules" "$work/three-get.log" && ! grep -q "warning: the leap cache\|other does not build" "$work/three-get.log" || { cat "$work/three-get.log" >&2; fail "three: rthree did not come whole, or with a warning ($plan)"; }
  settle
done
# Two packages apart from each other, of which the first brings a kernel image and the second none: what the get prepares while the image comes is
# the set of both, over which the first build starts. That build makes nothing of it again. The second one depends on more packages than the first, so
# that it comes after it.
mkdir -p "$pair/apart" "$pair/both"
printf 'import Lake\nopen Lake DSL\n\npackage apart\n\n' > "$pair/apart/lakefile.lean"
for p in low1 low2 low3 low4; do
  mkdir "$pair/$p"
  printf 'import Lake\nopen Lake DSL\n\npackage %s\n' $p > "$pair/$p/lakefile.lean"
  cp "$repo/bench/leap-build/root/lean-toolchain" "$pair/$p/"
  git -C "$pair/$p" init -q -b main
  git -C "$pair/$p" add -A
  git -C "$pair/$p" -c user.name=t -c user.email=t@t commit -qm $p
  printf 'require %s from git "%s" @ "main"\n' $p "$pair/$p" >> "$pair/apart/lakefile.lean"
done
printf '\n@[default_target]\nlean_lib Apart\n' >> "$pair/apart/lakefile.lean"
printf 'def Apart.one : Nat := 1\n' > "$pair/apart/Apart.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$pair/apart/"
(export HOME=$work/producer; cd "$pair/apart" && exec -a lake "$leap" update) > "$work/apart-update.log" 2>&1 || { cat "$work/apart-update.log" >&2; fail "both: lake update of apart failed"; }
rm -rf "$pair/apart/.lake"
git -C "$pair/apart" init -q -b main
git -C "$pair/apart" add -A
git -C "$pair/apart" -c user.name=t -c user.email=t@t commit -qm apart
cp "$repo/bench/leap-build/root/lean-toolchain" "$pair/both/"
printf 'import Lake\nopen Lake DSL\n\npackage both\n\nrequire dep from git "%s" @ "main"\nrequire apart from git "%s" @ "main"\n\n@[default_target]\nlean_lib Root\n' "$work/dep" "$pair/apart" > "$pair/both/lakefile.lean"
printf 'import Dep\nimport Apart\n\ntheorem Root.both : Dep.val + Apart.one = 42 := rfl\n' > "$pair/both/Root.lean"
export HOME=$work/producer
cp -r "$pair/both" "$pair/producer-both"
cd "$pair/producer-both"
(exec -a lake "$leap" update) > "$work/both-update.log" 2>&1 || { cat "$work/both-update.log" >&2; fail "both: lake update failed"; }
{ leap build @apart && leap build Root && leap cache pack "$work/served" apart; } > "$work/both-pack.log" 2>&1 || { cat "$work/both-pack.log" >&2; fail "both: building and packing apart failed"; }
grep "^packed apart (1 modules" "$work/both-pack.log" | grep -qv "kernel image" || { cat "$work/both-pack.log" >&2; fail "both: apart's archive does not hold its module alone"; }
settle
export HOME=$pair/home-both
home "$HOME"
cp -r "$pair/both" "$pair/consumer-both"
cd "$pair/consumer-both"
cp "$pair/producer-both/lake-manifest.json" .
leap cache get > "$work/both-get.log" 2>&1 || { cat "$work/both-get.log" >&2; fail "both: leap cache get failed"; }
prepared both "$work/both-get.log"
for said in "downloaded dep (" "downloaded apart (" "downloaded what a build derived from dep's"; do
  grep -qF "$said" "$work/both-get.log" || { cat "$work/both-get.log" >&2; fail "both: the get did not say \`$said\`"; }
done
of_both=$(grep -l "^Apart " "$HOME"/.cache/leap/sets/*/modules.txt | xargs -r grep -l "^Dep ") || true
[ -n "$of_both" ] || fail "both: the get left no set of both packages"
before=$(ready) || fail "both: the get left nothing ready"
leap build Root > "$work/both-build.log" 2>&1 || { cat "$work/both-build.log" >&2; fail "both: the first build failed"; }
[ "$(ready)" = "$before" ] || { diff <(echo "$before") <(ready) >&2; fail "both: the first build made ready what the get was to"; }
settle
stop
export HOME=$before_pair
cd "$work/$consumer-ws"
rm -rf "$pair"

# 9. A baseline: the workspace's dependencies as a published producer built them (here this binary's baseline of the
# producer's workspace, whose metadata the server serves as producer ID's and, with its baseline manifests copied under
# the keys of another build identity, as ID-copy's), taken whole as the workspace's dependency set without any index entry of theirs, which builds then use as
# it is, offline too. Refused: a producer of another Lean core, one of another toolchain set than its artifacts', and a
# dirty dependency checkout; once taken, a build refuses the selection when a dependency's revision, the artifact
# format or the toolchain set is not the one it was taken for (each as its selection records it), when its set is not
# the one its modules' artifacts make or is damaged (which a get again refuses too), or when it does not read. A plain
# get deselects it.
settle
# The producer: this binary's baseline of the producer's workspace (`leap cache build-baseline`, `leap cache
# pack-baseline`), its keys as release/cache-key.py --baseline computes them, into the server's directory.
(cd "$work/producer-ws" && HOME=$work/producer leap cache build-baseline && HOME=$work/producer leap cache pack-baseline "$work/baseline-out") \
  > "$work/baseline-pack.log" 2>&1 || { cat "$work/baseline-pack.log" >&2; fail "baseline: the producer's baseline did not build or pack"; }
"$leap" cache-identity > "$work/identity.json"
id=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["buildId"])' "$work/identity.json")
format=$(dirname "$(find "$work/served" -type d -name manifests | head -1)")
mkdir -p "$format/producers"
for p in base dep; do
  key=$(python3 -I "$repo/release/cache-key.py" --baseline "$work/identity.json" "$work/baseline-out/$p.baseline.json")
  grep -qxP "$p\t[0-9a-f]{40}\t$key" "$work/baseline-out/packages.tsv" || { cat "$work/baseline-out/packages.tsv" >&2; fail "baseline: cache-key.py's key of $p is not the binary's"; }
  # A pack the server has already, by its content, is the same: the release cache shares it.
  cp -al --update=none "$work/baseline-out/$p"/*/"$(basename "$format")"/. "$format/"
done
baseline_manifests=$(find "$work/baseline-out" -path '*/manifests/*')
[ -z "$baseline_manifests" ] || fail "baseline: the producer's baseline wrote ordinary manifests"
python3 -c 'import json, sys; sys.exit(not all(m["native"].startswith("v:") for m in json.load(open(sys.argv[1]))["modules"]))' "$work/baseline-out/dep.baseline.json" ||
  fail "baseline: the key of dep's baseline takes no verified native fingerprint of each of its modules"
# Publishing (release/cache-publish.sh, ROLE baseline): a baseline twice goes up as itself; another manifest under its key
# is refused, the server's kept.
lean_dir=$(ls "$work/baseline-out/base")
fmt=$(basename "$format")
base_key=$(awk -F'\t' '$1 == "base" {print $3}' "$work/baseline-out/packages.tsv")
for _ in 1 2; do
  bash "$repo/release/cache-publish.sh" "$work/baseline-out/base" "$work/published" "$lean_dir" "$fmt" "$base_key" baseline > "$work/publish.log" 2>&1 ||
    { cat "$work/publish.log" >&2; fail "baseline: publishing base's baseline (again) failed"; }
done
mkdir -p "$work/other/$lean_dir/$fmt/baselines"
cp -a "$work/baseline-out/dep/$lean_dir/$fmt/packs" "$work/other/$lean_dir/$fmt/"
cp "$work/baseline-out/dep/$lean_dir/$fmt/baselines"/*.json.zst "$work/other/$lean_dir/$fmt/baselines/$base_key.json.zst"
! bash "$repo/release/cache-publish.sh" "$work/other" "$work/published" "$lean_dir" "$fmt" "$base_key" baseline > "$work/publish.log" 2>&1 ||
  fail "baseline: another manifest under base's baseline key was published"
grep -q "another baseline manifest" "$work/publish.log" || { cat "$work/publish.log" >&2; fail "baseline: the refusal of another manifest does not say so"; }
cmp -s "$work/published/$lean_dir/$fmt/baselines/$base_key.json.zst" "$work/baseline-out/base/$lean_dir/$fmt/baselines/$base_key.json.zst" ||
  fail "baseline: the server's manifest under base's key is not the first one published"
export HOME=$work/baseline
home "$HOME"
mkdir "$work/baseline-ws"
tar -C "$work/producer-ws" --exclude=./.lake/leap --exclude=./.lake/build -cf - . | tar -C "$work/baseline-ws" -xf -
cd "$work/baseline-ws"
serve
# producer NAME [KEY=VALUE...]: producer NAME's metadata, this binary's but for KEY=VALUE, with each package's baseline
# manifest of this binary copied under the key NAME's metadata gives it (release/cache-key.py --baseline).
producer() {
  local name=$1; shift
  python3 -c 'import json, sys
m = json.load(open(sys.argv[1])); m["buildId"] = sys.argv[2]
for kv in sys.argv[3:]: k, v = kv.split("=", 1); m[k] = v
print(json.dumps(m))' "$work/identity.json" "$name" "$@" > "$format/producers/$name.json"
  for p in base dep; do
    cp "$format/baselines/$(python3 -I "$repo/release/cache-key.py" --baseline "$work/identity.json" "$work/baseline-out/$p.baseline.json").json.zst" \
      "$format/baselines/$(python3 -I "$repo/release/cache-key.py" --baseline "$format/producers/$name.json" "$work/baseline-out/$p.baseline.json").json.zst"
  done
}
producer "$id-copy"
producer "$id-core" coreId="$(printf '0%.0s' $(seq 64))"
producer "$id-base" baseKey="$(printf '1%.0s' $(seq 64))"
refused() { # refused LOG WHAT: the command before failed, and LOG says WHAT.
  grep -q -- "$2" "$1" || { cat "$1" >&2; fail "baseline: $1 does not refuse with \`$2\`"; }
}
! leap cache get --baseline="$id-core" > "$work/baseline-core.log" 2>&1 || fail "baseline: a baseline of another Lean core was taken"
refused "$work/baseline-core.log" "Lean core"
! leap cache get --baseline="$id-base" > "$work/baseline-base.log" 2>&1 || fail "baseline: a baseline of another toolchain set than its artifacts' was taken"
refused "$work/baseline-base.log" "another toolchain set than the producer's"
echo "-- edited" >> .lake/packages/dep/Dep.lean
! leap cache get --baseline="$id-copy" > "$work/baseline-dirty.log" 2>&1 || fail "baseline: a baseline over a dirty checkout was taken"
refused "$work/baseline-dirty.log" "not a clean checkout"
git -C .lake/packages/dep checkout -q -- Dep.lean
leap cache get --baseline="$id-copy" > "$work/baseline-get.log" 2>&1 || { cat "$work/baseline-get.log" >&2; fail "baseline: leap cache get --baseline failed"; }
grep -q "^took the baseline $id-copy: 68 dependency modules of 2 packages" "$work/baseline-get.log" || { cat "$work/baseline-get.log" >&2; fail "baseline: the get took no baseline set of the workspace's 68 dependency modules"; }
python3 - "$HOME/.cache/leap" .lake/leap <<'PY' || fail "baseline: the user's cache took index entries of the baseline"
import json, os, sys
cache, state = sys.argv[1], sys.argv[2]
selection = json.load(open(os.path.join(state, 'baseline.json')))
modules = {l.split()[1] for l in open(os.path.join(state, 'baselines', selection['set'], 'modules.txt'))} - {l.split()[1] for l in open(os.path.join(os.environ['HOME'], '.cache/leap/toolchains', os.listdir(os.path.join(os.environ['HOME'], '.cache/leap/toolchains'))[0], 'modules.txt'))}
index = os.path.join(cache, 'index')
entries = [json.load(open(os.path.join(index, f))) for f in os.listdir(index)] if os.path.isdir(index) else []
sys.exit(1 if not modules or any(e.get('artifact') in modules for e in entries) else 0)
PY
stop
leap build --offline Root Proof > "$work/baseline-build.log" 2>&1 || { cat "$work/baseline-build.log" >&2; fail "baseline: the offline build over the baseline set failed"; }
! grep -q "Built \(Dep\|Base\)" "$work/baseline-build.log" || { cat "$work/baseline-build.log" >&2; fail "baseline: the build built a dependency module the baseline holds"; }
no_cache_failure "$work/baseline-build.log"
# with_selection PY WHAT: a build after PY changed the selection (`s`, its JSON) refuses with WHAT; the selection restored.
with_selection() {
  cp .lake/leap/baseline.json "$work/selection.json"
  python3 -c "import json; s = json.load(open('.lake/leap/baseline.json')); $1; json.dump(s, open('.lake/leap/baseline.json', 'w'))"
  ! leap build --offline Root > "$work/baseline-changed.log" 2>&1 || fail "baseline: a build took a selection changed by $1"
  refused "$work/baseline-changed.log" "$2"
  cp "$work/selection.json" .lake/leap/baseline.json
}
with_selection 's["format"] = "0" * 64' "another artifact format"
with_selection 's["toolchain"] = "0" * 64' "over another toolchain set"
# A selection of another revision of dep: the key of the producer's manifest of it, which the revision is of.
with_selection 's["packages"] = [[p, "0" * 64 if p == "dep" else k] for p, k in s["packages"]]' "other revisions"
with_selection 's["set"] = "0" * 64' "of a set not of its modules' artifacts"
# damaged WHAT: a build after the command before damaged the selected set refuses it, and so does a get of the baseline
# again; the set restored from $work/set.
set=.lake/leap/baselines/$(python3 -c 'import json; print(json.load(open(".lake/leap/baseline.json"))["set"])')
cp -a "$set" "$work/set"
damaged() {
  ! leap build --offline Root > "$work/baseline-damaged.log" 2>&1 || fail "baseline: a build took a set whose $1"
  refused "$work/baseline-damaged.log" "is damaged"
  serve
  ! leap cache get --baseline="$id-copy" > "$work/baseline-damaged-get.log" 2>&1 || fail "baseline: a get took again a set whose $1"
  refused "$work/baseline-damaged-get.log" "a damaged baseline set"
  stop
  rm -rf "$set"
  cp -a "$work/set" "$set"
}
rm "$set/layers"
damaged "layers are gone"
python3 -c 'import sys; p = sys.argv[1] + "/modules.txt"; lines = open(p).read().splitlines(True); m, _ = lines[-1].split(); lines[-1] = m + " " + "0" * 64 + "\n"; open(p, "w").writelines(lines)' "$set"
damaged "last module has another artifact"
rm "$(find "$set/artifacts" -type f | head -1)"
damaged "artifact is gone"
cp .lake/leap/baseline.json "$work/selection.json"
echo garbage > .lake/leap/baseline.json
! leap build --offline Root > "$work/baseline-garbage.log" 2>&1 || fail "baseline: a build took a selection that does not read"
refused "$work/baseline-garbage.log" "not a baseline selection"
cp "$work/selection.json" .lake/leap/baseline.json
serve
leap cache get > "$work/baseline-plain.log" 2>&1 || { cat "$work/baseline-plain.log" >&2; fail "baseline: a plain get after the baseline failed"; }
[ ! -e .lake/leap/baseline.json ] || fail "baseline: a plain get left the baseline selected"
settle
echo "deferred-tier: pass"
