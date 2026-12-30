#!/usr/bin/env bash
# End-to-end check for pre-boxing LCNF mono loop-state flattening through `leap build`:
# builds a native executable covering flattened loop shapes (for, while, break, if join point,
# user struct, iterator pipeline, Array.push in-place update, nested loops, zipped iterators,
# and a 0-iteration declined loop) with both `leap build` and stock `lean`/`leanc`, verifies
# that flattened workers are linked (and the declined loop is not), and compares stdout and
# `IO.getNumHeartbeats` across 0, 1, and many iterations.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=${LEAP_BIN:-$repo/leap/target/release/leap-elab}
if [ -n "${LEAP_TOOLCHAIN:-}" ]; then
  toolchain=$LEAP_TOOLCHAIN
else
  name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
  [[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
  toolchain=$scratch/deps/leap/$name
fi
[ -f "$toolchain/modules.txt" ] || { echo "flat-loop: missing toolchain set $toolchain" >&2; exit 2; }
native_dir=$(dirname "$leap")/native
ls "$native_dir"/*.so > /dev/null 2>&1 || { echo "flat-loop: missing native .so in $native_dir" >&2; exit 2; }

export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
stock="$ELAN_HOME/toolchains/$LEAN_ELAN"
[ -x "$stock/bin/lean" ] || { echo "flat-loop: missing stock toolchain at $stock" >&2; exit 2; }
[ -x "$stock/bin/leanc" ] || { echo "flat-loop: missing stock leanc at $stock" >&2; exit 2; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

home=$work/home
dist=$work/dist
kit=$work/kit
mkdir -p "$home" "$dist/bin" "$kit/bin" "$kit/lib/lean"

# Assemble a lightweight local distribution + direct-LLVM executable kit backed by stock's toolchain.
# Hardlink (or copy across filesystems) `leap-elab` so `current_exe()` resolves inside `$dist/bin/`
# and reads `$dist/metadata.json`.
ln "$leap" "$dist/bin/leap-elab" 2>/dev/null || cp "$leap" "$dist/bin/leap-elab"
ln -s leap-elab "$dist/bin/leap"
ln -s "$toolchain" "$dist/toolchain"
ln -s "$native_dir" "$dist/bin/native"
ln -s "$stock/include" "$kit/include"
for b in clang ld.lld llvm-ar; do
  ln -s "$stock/bin/$b" "$kit/bin/$b"
done
llvm_nm="$(rustc --print sysroot)/lib/rustlib/$(uname -m)-unknown-linux-gnu/bin/llvm-nm"
if [ -x "$llvm_nm" ]; then
  ln -s "$llvm_nm" "$kit/bin/llvm-nm"
elif command -v llvm-nm >/dev/null 2>&1; then
  ln -s "$(command -v llvm-nm)" "$kit/bin/llvm-nm"
elif command -v nm >/dev/null 2>&1; then
  ln -s "$(command -v nm)" "$kit/bin/llvm-nm"
fi
for f in "$stock"/lib/*.o "$stock"/lib/*.a "$stock"/lib/*.so* "$stock"/lib/glibc "$stock"/lib/clang; do
  [ -e "$f" ] && ln -s "$f" "$kit/lib/$(basename "$f")"
done
for f in libleancpp libLean libStd libInit libleanrt libcadical libLake libLeanExport; do
  [ -e "$stock/lib/lean/$f.a" ] && ln -s "$stock/lib/lean/$f.a" "$kit/lib/lean/$f.a"
done

abi_file="$repo/release/executable-abi/$LEAN_ELAN.tsv"
loaders_file="$repo/release/executable-loaders/$LEAN_ELAN.tsv"
[ -f "$abi_file" ] || { echo "flat-loop: missing $abi_file" >&2; exit 2; }
[ -f "$loaders_file" ] || { echo "flat-loop: missing $loaders_file" >&2; exit 2; }
cp "$abi_file" "$kit/abi.tsv"
cp "$loaders_file" "$kit/loaders.tsv"

id_json=$(HOME="$home" LEAP_TOOLCHAIN="$toolchain" "$dist/bin/leap-elab" cache-identity)
ver_line=$(HOME="$home" LEAP_TOOLCHAIN="$toolchain" "$dist/bin/leap" --version)
patch="${LEAN_VERSION#v}"
python3 - "$id_json" "$ver_line" "$dist" "$kit" "$home" "$LEAN_TOOLCHAIN" "$patch" <<'PY'
import hashlib, json, os, re, sys
from pathlib import Path

id_info = json.loads(sys.argv[1])
ver = sys.argv[2]
dist, kit, home = map(Path, sys.argv[3:6])
tc_name, patch = sys.argv[6], sys.argv[7]
m = re.search(r"\(([^,]+),", ver)
rev = m.group(1) if m else "unknown"
abi_sha = hashlib.sha256((kit / "abi.tsv").read_bytes()).hexdigest()
loaders_sha = hashlib.sha256((kit / "loaders.tsv").read_bytes()).hexdigest()
kit_sum = hashlib.sha256((id_info["buildId"] + id_info["baseKey"] + abi_sha).encode()).hexdigest()
meta = {
    "toolchain": tc_name,
    "platform": f"linux-{os.uname().machine}",
    "revision": rev,
    "buildId": id_info["buildId"],
    "baseKey": id_info["baseKey"],
    "executableKits": {
        patch: {"sha256": kit_sum, "abi": abi_sha, "loaders": loaders_sha}
    },
}
(dist / "metadata.json").write_text(json.dumps(meta, indent=1) + "\n")
ident = dict(meta)
ident.pop("executableKits")
ident.update(patch=patch, abi=abi_sha, loaders=loaders_sha)
(kit / "identity.json").write_text(json.dumps(ident, indent=1) + "\n")
kits_dir = home / ".cache/leap/executable-kits"
kits_dir.mkdir(parents=True, exist_ok=True)
link = kits_dir / kit_sum
if link.is_symlink() or link.exists():
    link.unlink()
link.symlink_to(kit)
PY

ws=$work/ws
mkdir -p "$ws"
printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws/lean-toolchain"
cat > "$ws/lakefile.toml" <<'TOML'
name = "flatloop_e2e"
defaultTargets = ["flatloop_e2e"]

[[lean_lib]]
name = "ModLoop"

[[lean_exe]]
name = "flatloop_e2e"
root = "Main"
TOML

cat > "$ws/ModLoop.lean" <<'LEAN'
module

public section

@[noinline]
def modSumLoop (n : Nat) (s0 s1 : UInt64) : UInt64 := Id.run do
  let mut a : UInt64 := s0
  let mut b : UInt64 := s1
  for i in [0:n] do
    a := a + b + i.toUInt64
    b := b ^^^ (a + 1)
  return a + b

end
LEAN

cat > "$ws/Main.lean" <<'LEAN'
import Std.Data.Iterators
import ModLoop

structure Ext4 where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

@[noinline]
def gcdFor (rounds : Nat) (a b : UInt64) (f0 g0 f1 g1 : Int64) :
    UInt64 × UInt64 × Int64 × Int64 × Int64 × Int64 := Id.run do
  let mut a := a; let mut b := b
  let mut f0 := f0; let mut g0 := g0; let mut f1 := f1; let mut g1 := g1
  for _ in [:rounds] do
    if a &&& 1 == 0 then
      a := a >>> 1; f1 := f1 * 2; g1 := g1 * 2
    else if a < b then
      let a' := (b - a) >>> 1; let b' := a
      let f0' := f1 - f0; let g0' := g1 - g0
      let f1' := f0 * 2; let g1' := g0 * 2
      a := a'; b := b'; f0 := f0'; g0 := g0'; f1 := f1'; g1 := g1'
    else
      a := (a - b) >>> 1; f0 := f0 - f1; g0 := g0 - g1; f1 := f1 * 2; g1 := g1 * 2
  return (a, b, f0, g0, f1, g1)

@[noinline]
def whileFour (n : Nat) (s0 s1 s2 s3 : UInt64) : UInt64 := Id.run do
  let mut i := 0
  let mut v0 := s0; let mut v1 := s1; let mut v2 := s2; let mut v3 := s3
  while i < n do
    v0 := v0 + v1 + i.toUInt64
    v1 := v1 ^^^ (v2 * 3)
    v2 := v2 + v3 + 7
    v3 := v3 ^^^ v0
    i := i + 1
  return v0 ^^^ v1 ^^^ v2 ^^^ v3

@[noinline]
def breakFor (xs : Array UInt64) (target : UInt64) : UInt64 × UInt64 := Id.run do
  let mut sum : UInt64 := xs.size.toUInt64
  let mut cnt : UInt64 := target ^^^ 1
  for x in xs do
    if x == target then break
    sum := sum + x
    cnt := cnt + 1
  return (sum, cnt)

@[noinline]
def ifLoop (xs : Array UInt64) (s0 s1 : UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := s0
  let mut b : UInt64 := s1
  for i in [0:xs.size] do
    let v := xs[i]!
    if v % 2 == 0 then a := a + v else b := b ^^^ v
  return (a, b)

@[noinline]
def ifLoopConst (xs : Array UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := 0
  let mut b : UInt64 := 1
  for i in [0:xs.size] do
    let v := xs[i]!
    if v % 2 == 0 then a := a + v else b := b ^^^ v
  return (a, b)

@[noinline]
def sumExt4 (n : Nat) (a0 b0 c0 d0 : UInt64) : UInt64 := Id.run do
  let mut st : Ext4 := ⟨a0, b0, c0, d0⟩
  for i in [0:n] do
    let u := i.toUInt64
    st := ⟨st.a + u, st.b ^^^ u, st.c + st.a, st.d ^^^ st.b⟩
  return st.a + st.b + st.c + st.d

@[noinline]
def iterTake (xs : Array Nat) (k : Nat) : Nat := Id.run do
  let mut s : Nat := 0
  for x in (xs.iter.filter (· % 2 == 0)).take k do
    s := s + x
  return s

@[noinline]
def pairArrayFor (n : Nat) : Array Nat × Nat := Id.run do
  let mut arr : Array Nat := #[]
  let mut s : Nat := 0
  for i in [0:n] do
    arr := arr.push i
    s := s + i
  return (arr, s)

@[noinline]
def innerOuter (outer inner : Nat) (s0 s1 : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for _ in [0:outer] do
    let mut a : UInt64 := s0 + acc
    let mut b : UInt64 := s1 ^^^ acc
    let mut j : Nat := 0
    while j < inner do
      a := a + b
      b := b ^^^ a
      j := j + 1
    acc := acc + a + b
  return acc

@[noinline]
def zipArrays (a b : Array Nat) : Nat := Id.run do
  let mut acc : Nat := 0
  for (x, y) in a.iter.zip b.iter do
    acc := acc + x + y
  return acc

section ExtractClosedOff
set_option compiler.extract_closed false

@[noinline]
def closedOffLoop (n : Nat) (k : UInt64) : UInt64 := Id.run do
  let mut a : UInt64 := 1
  let mut b : UInt64 := 2
  for i in [0:n] do
    let tag : Array UInt64 := #[10, 20, 30]
    a := a + tag[i % 3]! + k
    b := b ^^^ (a + i.toUInt64)
  return a + b

end ExtractClosedOff

def runCase (name : String) (f : Unit → String) : IO Unit := do
  let h0 ← IO.getNumHeartbeats
  let out := f ()
  let h1 ← IO.getNumHeartbeats
  IO.println s!"{name} {out}"
  IO.eprintln s!"HB {name} {h1 - h0}"

def main (args : List String) : IO Unit := do
  let n := match args with | [s] => s.toNat! | _ => 0
  let xsU64 : Array UInt64 := Array.ofFn (n := n) fun i => (i.val * 37 + 11).toUInt64
  let xsNat : Array Nat := Array.ofFn (n := n) fun i => i.val * 3 + 1
  let ysNat : Array Nat := Array.ofFn (n := n) fun i => i.val * 5 + 2
  runCase "gcdFor" fun () =>
    let (a, b, f0, g0, f1, g1) := gcdFor n 0x9E3779B97F4A7C15 0xC2B2AE3D27D4EB4F 1 0 0 1
    s!"{a},{b},{f0},{g0},{f1},{g1}"
  runCase "whileFour" fun () => s!"{whileFour n 1 2 3 4}"
  runCase "breakFor" fun () =>
    let (s, c) := breakFor xsU64 999999999
    s!"{s},{c}"
  runCase "ifLoop" fun () =>
    let (a, b) := ifLoop xsU64 13 29
    s!"{a},{b}"
  runCase "ifLoopConst" fun () =>
    let (a, b) := ifLoopConst xsU64
    s!"{a},{b}"
  runCase "sumExt4" fun () => s!"{sumExt4 n 3 5 7 11}"
  runCase "iterTake" fun () => s!"{iterTake xsNat n}"
  runCase "pairArrayFor" fun () =>
    let (arr, s) := pairArrayFor n
    s!"{arr.size},{s}"
  runCase "innerOuter" fun () =>
    let inner := if n == 0 then 0 else if n == 1 then 1 else 20
    let outer := if n == 0 then 0 else if n == 1 then 1 else 25
    s!"{innerOuter outer inner 17 31}"
  runCase "zipArrays" fun () => s!"{zipArrays xsNat ysNat}"
  runCase "modSumLoop" fun () => s!"{modSumLoop n 11 23}"
  runCase "closedOffLoop" fun () => s!"{closedOffLoop n 7}"
LEAN

# 1. Build with stock lean + leanc
stock_bin=$work/flatloop_e2e.stock
LEAN_PATH="$stock/lib/lean" LEAN_SYSROOT="$stock" \
  "$stock/bin/lean" --root="$ws" -o "$work/ModLoop.olean" -c "$work/ModLoop.c" "$ws/ModLoop.lean"
LEAN_PATH="$work:$stock/lib/lean" LEAN_SYSROOT="$stock" \
  "$stock/bin/lean" --root="$ws" -o "$work/Main.olean" -c "$work/Main.c" "$ws/Main.lean"
LEAN_SYSROOT="$stock" "$stock/bin/leanc" -O3 -DNDEBUG "$work/ModLoop.c" "$work/Main.c" -o "$stock_bin"

# 2. Build with leap build (direct LLVM)
(cd "$ws" && HOME="$home" LEAP_TOOLCHAIN="$toolchain" "$dist/bin/leap" build --no-cache --offline)
leap_bin="$ws/.lake/build/bin/flatloop_e2e"
[ -x "$leap_bin" ] || { echo "flat-loop: leap build did not produce $leap_bin" >&2; exit 1; }
if grep -aq "LEAPEXE1" "$leap_bin"; then
  echo "flat-loop: $leap_bin fell back to launcher instead of native direct-LLVM ELF" >&2
  exit 1
fi

# 3. Verify _leap_flat symbols linked for flattened loops (small workers like breakFor may inline
# completely into their caller under -O3, so all 10 cases are also verified by heartbeat reduction
# below) and absent for declined ifLoopConst.
syms=$(nm "$leap_bin" | grep -E " [tT] .*leap__flat" || true)
for fn in gcdFor whileFour ifLoop sumExt4 iterTake pairArrayFor innerOuter zipArrays modSumLoop; do
  if ! grep -q "${fn}_spec" <<< "$syms"; then
    echo "flat-loop: missing _leap_flat worker for $fn" >&2
    echo "$syms" >&2
    exit 1
  fi
done
if grep -q "ifLoopConst_spec" <<< "$syms"; then
  echo "flat-loop: unexpected _leap_flat worker for declined ifLoopConst" >&2
  exit 1
fi

# 4. Run 0, 1, and 500 iterations: exact stdout parity, deterministic heartbeats, hb_leap <= hb_stock
python3 - "$stock_bin" "$leap_bin" <<'PY'
import subprocess, sys

stock_bin, leap_bin = sys.argv[1], sys.argv[2]

def run(exe, n):
    p = subprocess.run([exe, str(n)], capture_output=True, text=True, check=True)
    hbs = {}
    for line in p.stderr.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "HB":
            hbs[parts[1]] = int(parts[2])
    return p.stdout, hbs

must_save_at_500 = {
    "gcdFor", "whileFour", "breakFor", "ifLoop", "sumExt4",
    "iterTake", "pairArrayFor", "innerOuter", "zipArrays", "modSumLoop",
}

for n in (0, 1, 500):
    s_out, s_hb = run(stock_bin, n)
    l_out1, l_hb1 = run(leap_bin, n)
    l_out2, l_hb2 = run(leap_bin, n)
    if s_out != l_out1 or l_out1 != l_out2:
        raise SystemExit(f"stdout mismatch at n={n}:\nstock:\n{s_out}\nleap:\n{l_out1}")
    if l_hb1 != l_hb2:
        raise SystemExit(f"non-deterministic heartbeats at n={n}: {l_hb1} != {l_hb2}")
    for name, sh in s_hb.items():
        lh = l_hb1[name]
        if lh > sh:
            raise SystemExit(f"heartbeat regression at n={n} for {name}: leap={lh} > stock={sh}")
        if n == 500 and name in must_save_at_500 and lh >= sh:
            raise SystemExit(f"expected heartbeat savings at n=500 for {name}: leap={lh} vs stock={sh}")
        print(f"n={n:3d} {name:14s} stock={sh:6d} leap={lh:6d} delta={lh - sh:+6d}")
print("flat-loop e2e OK (0, 1, 500 iterations)")
PY

# 5. Verify graceful fallback when a program declares a name that collides with `Lean.*`
# (the standalone helper imports `Lean` + `LeapExeFlatLoop` alongside the user's module):
# `leap build` must warn and still build a working native executable without overlays.
ws_col=$work/ws_col
mkdir -p "$ws_col"
printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws_col/lean-toolchain"
cat > "$ws_col/lakefile.toml" <<'TOML'
name = "flatloop_collide"
defaultTargets = ["flatloop_collide"]

[[lean_exe]]
name = "flatloop_collide"
root = "Main"
TOML
cat > "$ws_col/Main.lean" <<'LEAN'
def Lean.Compiler.LCNF.Simp.Config : Nat := 42

@[noinline]
def sumLoop (n : Nat) : Nat := Id.run do
  let mut s : Nat := 0
  let mut c : Nat := 0
  for i in [0:n] do
    s := s + i
    c := c + 1
  return s + c

def main : IO Unit :=
  IO.println s!"{Lean.Compiler.LCNF.Simp.Config}:{sumLoop 10}"
LEAN
col_log=$work/collide.log
if ! (cd "$ws_col" && HOME="$home" LEAP_TOOLCHAIN="$toolchain" "$dist/bin/leap" build --no-cache --offline) >"$col_log" 2>&1; then
  cat "$col_log" >&2
  echo "flat-loop: collision build failed" >&2
  exit 1
fi
col_bin="$ws_col/.lake/build/bin/flatloop_collide"
[ -x "$col_bin" ] || { cat "$col_log" >&2; echo "flat-loop: collision build did not produce $col_bin" >&2; exit 1; }
if grep -aq "LEAPEXE1" "$col_bin"; then
  cat "$col_log" >&2
  echo "flat-loop: collision binary fell back to launcher" >&2
  exit 1
fi
if ! grep -q "skipping loop flattening" "$col_log"; then
  cat "$col_log" >&2
  echo "flat-loop: expected loop-flattening warning on Lean.* collision" >&2
  exit 1
fi
col_out=$("$col_bin")
[ "$col_out" = "42:55" ] || { echo "flat-loop: unexpected collision output: $col_out" >&2; exit 1; }
echo "flat-loop collision fallback OK"
