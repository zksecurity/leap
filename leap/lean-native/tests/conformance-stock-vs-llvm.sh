#!/usr/bin/env bash
# Conformance suite comparing stock Lean native executables against direct-LLVM (`leap-llvm-exe`)
# linking stock's runtime & core archives, across:
#   1. CoreOps: Init/Std lean.h inlines (Nat/Int small+big, UInt/Int8..64, Float/Float32 NaN/clamp,
#      Array/ByteArray/FloatArray, String ASCII+UTF8, Thunk, Task, IO.getNumHeartbeats, argv/exit).
#   2. CInterop: stock-compiled C object reading scalar globals, calling zero-arg IO, 17-arg
#      unboxed @[export] (zeroext on UInt8/UInt16), 17-arg boxed closure, and cross-boundary alloc/free.
#   3. MultiMod: multi-module user program with cross-object @t_ and 17-arg tailcc calls,
#      non-closed static ground def (`#[1, 2, 3]`) + absolute IO.getNumHeartbeats, names with
#      embedded dots, `builtin_initialize`/`initialize`/`@[init]` of every scalar type, and
#      package-prefixed (`lp_<pkg>_*`) modules via `--setup`.
#   4. MetaMod: `module` files with `meta import Lean`, exercising `runtime_initialize_*` /
#      `meta_initialize_*` and verifying the binary links without `libLean.a` / `lean_initialize`.
#   5. LeanKernelElab: import Lean (stock libLean.a + libleancpp.a): importModules, addDecl of
#      every kind (incl. Nat/String literals & Quot.lift), Kernel.check/whnf/isDefEq, mkCasesOn,
#      instantiateMVars with delayed assignments, Expr externs, and heartbeats.
#   6. InterpElab: --support-interpreter (--export-dynamic) elaborating a Lean file with #eval
#      that calls native symbols (including a dotted name) compiled by our emitter via dlsym.
#
# Usage: conformance-stock-vs-llvm.sh <leap-llvm-exe-bin> <stock-toolchain-dir> [cache-dir]
set -euo pipefail

BIN=${1:?usage: $0 <leap-llvm-exe-bin> <stock-toolchain-dir> [cache-dir]}
STOCK=${2:?usage: $0 <leap-llvm-exe-bin> <stock-toolchain-dir> [cache-dir]}
CACHE=${3:-}

WORK=$(mktemp -d)
trap 'rm -rf -- "$WORK"' EXIT
if [ -z "$CACHE" ]; then
  CACHE="$WORK/cache"
fi
mkdir -p "$WORK/src" "$WORK/out" "$CACHE"

LEAN="$STOCK/bin/lean"
LEANC="$STOCK/bin/leanc"
STOCK_LIB="$STOCK/lib/lean"

build_stock() {
  local mod=$1
  local _needs_lean=$2
  local support_interp=$3
  shift 3
  local out="$WORK/out/${mod}.stock"

  local args=(-O3 -DNDEBUG -o "$out" "$WORK/out/${mod}.c")
  if [ "$#" -gt 0 ]; then
    args+=("$@")
  fi
  if [ "$support_interp" = "1" ]; then
    args+=("-rdynamic")
  fi
  "$LEANC" "${args[@]}"
}

compile_lean_ir() {
  local mod=$1
  shift 1
  LEAN_PATH="$WORK/out:$STOCK_LIB" "$LEAN" "$@" \
    --root="$WORK/src" \
    -o "$WORK/out/${mod}.olean" \
    -c "$WORK/out/${mod}.c" \
    "$WORK/src/${mod}.lean"
}

FAILS=0
run_and_compare() {
  local name=$1
  local stock_bin=$2
  local llvm_bin=$3
  shift 3
  local s_out="$WORK/out/${name}.stock.out"
  local s_err="$WORK/out/${name}.stock.err"
  local l_out="$WORK/out/${name}.llvm.out"
  local l_err="$WORK/out/${name}.llvm.err"

  set +e
  LEAN_SYSROOT="$STOCK" LEAN_PATH="$WORK/out:$STOCK_LIB" "$stock_bin" "$@" >"$s_out" 2>"$s_err"
  local s_rc=$?
  LEAN_SYSROOT="$STOCK" LEAN_PATH="$WORK/out:$STOCK_LIB" "$llvm_bin" "$@" >"$l_out" 2>"$l_err"
  local l_rc=$?
  set -e

  if [ "$s_rc" -ne "$l_rc" ]; then
    echo "FAIL [$name]: exit code mismatch (stock=$s_rc llvm=$l_rc)" >&2
    echo "--- stock stderr ---"; cat "$s_err" >&2
    echo "--- llvm stderr ---"; cat "$l_err" >&2
    FAILS=$((FAILS + 1))
    return
  fi
  if [ "$name" != "CoreOps" ] && [ "$l_rc" -ne 0 ]; then
    echo "FAIL [$name]: expected exit code 0, got $l_rc" >&2
    echo "--- stock stderr ---"; cat "$s_err" >&2
    echo "--- llvm stderr ---"; cat "$l_err" >&2
    FAILS=$((FAILS + 1))
    return
  fi
  if ! diff -u "$s_out" "$l_out"; then
    echo "FAIL [$name]: stdout mismatch" >&2
    FAILS=$((FAILS + 1))
    return
  fi
  if ! diff -u "$s_err" "$l_err"; then
    echo "FAIL [$name]: stderr mismatch" >&2
    FAILS=$((FAILS + 1))
    return
  fi
  echo "PASS [$name] (rc=$l_rc, $(wc -l < "$l_out") stdout lines)"
}

MULMOD_LINE='"no-mulMod"'
if grep -q "def mulMod" "$STOCK/src/lean/Init/Data/UInt/Basic.lean" 2>/dev/null; then
  MULMOD_LINE='toString (UInt64.mulMod 10000000000000 10000000000000 1000000007)'
fi

# ==============================================================================
# 1. CoreOps: Init/Std lean.h inlines, heartbeats, tasks, argv, exit code
# ==============================================================================
cat >"$WORK/src/CoreOps.lean" <<'EOF'
import Std

def testNat : String :=
  let big1 : Nat := (1 <<< 80) + 123456789
  let big2 : Nat := (1 <<< 79) + 987654321
  let s := [
    toString (Nat.add 40 2),
    toString (Nat.sub 5 10),
    toString (Nat.mul 1000000000 1000000000),
    toString (Nat.div 17 0),
    toString (Nat.mod 17 0),
    toString (big1 + big2),
    toString (big1 - big2),
    toString (big1 * 3),
    toString (big1 / big2),
    toString (big1 % big2),
    toString (big1 &&& big2),
    toString (big1 ||| big2),
    toString (big1 ^^^ big2),
    toString (big1 <<< 5),
    toString (big1 >>> 75),
    toString (Nat.pred 0),
    toString (Nat.pred big1),
    toString (hash big1 == hash (big1 + 0)),
    toString (decide (big1 < big2)),
    toString (decide (big2 <= big1))
  ]
  String.intercalate "," s

def testInt : String :=
  let b1 : Int := -((1 <<< 70 : Nat) : Int) - 7
  let b2 : Int := ((1 <<< 68 : Nat) : Int) + 5
  let s := [
    toString ((-17 : Int) / 5),
    toString ((-17 : Int) % 5),
    toString (Int.ediv (-17) 5),
    toString (Int.emod (-17) 5),
    toString (Int.ediv (-17) (-5)),
    toString (Int.emod (-17) (-5)),
    toString ((7 : Int) / 0),
    toString ((7 : Int) % 0),
    toString (Int.natAbs (-42)),
    toString (Int.natAbs b1),
    toString (b1 + b2),
    toString (b1 - b2),
    toString (b1 * (-3)),
    toString (b1 / b2),
    toString (b1 % b2),
    toString (Int.ediv b1 b2),
    toString (Int.emod b1 b2),
    toString (decide (b1 < b2)),
    toString (decide (b1 <= b1)),
    toString (Int.negSucc ((1 <<< 65 : Nat)))
  ]
  String.intercalate "," s

def testFixedInts : String :=
  let u8 : UInt8 := 200
  let u16 : UInt16 := 50000
  let u32 : UInt32 := 3000000000
  let u64 : UInt64 := 18000000000000000000
  let i8min : Int8 := -128
  let i16min : Int16 := -32768
  let i32min : Int32 := -2147483648
  let i64min : Int64 := -9223372036854775808
  let big : Nat := (1 <<< 90) + 0x123456789abcdef0
  let s := [
    toString (u8 / 0), toString (u8 % 0), toString (u8.log2),
    toString (u16 / 3), toString (u16.log2),
    toString (u32.log2), toString (u64.log2),
    __MULMOD_LINE__,
    toString (mixHash 12345 67890),
    toString (UInt8.ofNat big), toString (UInt16.ofNat big),
    toString (UInt32.ofNat big), toString (UInt64.ofNat big),
    toString (i8min / (-1)), toString (i8min % (-1)), toString (i8min / 0), toString (i8min.abs),
    toString (i16min / (-1)), toString (i32min / (-1)),
    toString (i64min / (-1)), toString (i64min % (-1)), toString (i64min >>> 4),
    toString (i64min.toInt), toString (Int64.ofInt (-((1 <<< 70 : Nat) : Int) - 9)),
    toString (true.toUInt8), toString (true.toInt64)
  ]
  String.intercalate "," s

def testFloats : String :=
  let nan64 : Float := 0.0 / 0.0
  let nan32 : Float32 := 0.0 / 0.0
  let s := [
    toString ((3.5 : Float) + 1.25),
    toString ((-5.5 : Float).toUInt8),
    toString ((300.0 : Float).toUInt8),
    toString (nan64.toUInt64),
    toString (nan64.toInt64),
    toString ((-200.0 : Float).toInt8),
    toString ((200.0 : Float).toInt8),
    toString (Float.minimum 3.0 2.0),
    toString (Float.maximum 3.0 2.0),
    toString (Float.isNaN (Float.minimum nan64 2.0)),
    toString (Float.minimumNumber nan64 2.0),
    toString (Float.maximumNumber nan64 2.0),
    toString ((2.5 : Float32).toFloat),
    toString (nan32.toInt32),
    toString ((1000.0 : Float32).toUInt8)
  ]
  String.intercalate "," s

def testContainers : String :=
  let a := (#[10, 20, 30] : Array Nat).push 40 |>.swapIfInBounds 0 3 |>.pop
  let ba := ByteArray.emptyWithCapacity 8 |>.push 1 |>.push 255 |>.set! 0 42
  let fa := FloatArray.emptyWithCapacity 4 |>.push 1.5 |>.push 2.5 |>.set! 1 9.5
  let str := ("hi" ++ "—").push '!' |>.push 'λ'
  let th := Thunk.mk fun _ => 100 + 23
  let s := [
    toString a,
    toString ba.size, toString (ba.get! 0), toString (ba.get! 1), toString (ba.get! 99),
    toString fa.size, toString (fa.get! 1), toString (fa.get! 99),
    str, toString str.length, toString str.utf8ByteSize,
    toString (str == "hi—!λ"), toString (decide (str < "z")),
    toString th.get, toString (Thunk.pure 77).get
  ]
  String.intercalate "," s

inductive TwoCell where
  | pair (a b : Nat)
  | empty

@[noinline] def resetOrDrop (c : TwoCell) (keep : Bool) : TwoCell :=
  match c with
  | .pair a b => if keep then .pair (b + 1) (a + 2) else .empty
  | .empty => .empty

@[noinline] def cellTag : TwoCell → Nat
  | .pair a b => a * 100 + b
  | .empty => 0

def testResetDel : String :=
  -- Exercise Reset + Reuse and Reset + Del on both exclusive and shared objects.
  let shared := TwoCell.pair 3 4
  let r1 := resetOrDrop shared false
  let r2 := resetOrDrop shared true
  let r3 := resetOrDrop (TwoCell.pair 5 6) false
  let r4 := resetOrDrop (TwoCell.pair 7 8) true
  s!"{cellTag shared},{cellTag r1},{cellTag r2},{cellTag r3},{cellTag r4}"

def main (args : List String) : IO UInt32 := do
  IO.println s!"args={args}"
  IO.println s!"nat={testNat}"
  IO.println s!"int={testInt}"
  IO.println s!"fix={testFixedInts}"
  IO.println s!"flt={testFloats}"
  IO.println s!"cnt={testContainers}"
  IO.println s!"rdel={testResetDel}"
  let t1 := Task.spawn fun _ => (List.range 100).foldl (· + ·) 0
  let t2 := Task.map (· * 2) t1
  let t3 := Task.bind t2 fun n => Task.pure (n + 1)
  IO.println s!"task={t3.get}"
  let hb0 ← IO.getNumHeartbeats
  let mut acc : List Nat := []
  for i in [0:50] do
    acc := i :: acc
  let hb1 ← IO.getNumHeartbeats
  IO.println s!"hb_delta={hb1 - hb0} len={acc.length}"
  return 7
EOF
sed -i "s|__MULMOD_LINE__|$MULMOD_LINE|" "$WORK/src/CoreOps.lean"

compile_lean_ir CoreOps
build_stock CoreOps 0 0
"$BIN" --root CoreOps --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/CoreOps.llvm" >/dev/null
run_and_compare CoreOps "$WORK/out/CoreOps.stock" "$WORK/out/CoreOps.llvm" alpha beta

# ==============================================================================
# 2. CInterop: stock-compiled C object against stock lean.h
# ==============================================================================
cat >"$WORK/src/CInterop.lean" <<'EOF'
@[export my_scalar_u64]
def myScalarU64 : UInt64 := 0x1122334455667788

@[export my_scalar_u8]
def myScalarU8 : UInt8 := 0xAB

@[export my_zero_io]
def myZeroIO : IO UInt32 := do
  IO.println "from-zero-io"
  return 42

@[export my_unboxed17]
def myUnboxed17
    (a1 : UInt8) (a2 : UInt16) (a3 : UInt32) (a4 : UInt64)
    (a5 : UInt8) (a6 : UInt16) (a7 : UInt32) (a8 : UInt64)
    (a9 : UInt8) (a10 : UInt16) (a11 : UInt32) (a12 : UInt64)
    (a13 : UInt8) (a14 : UInt16) (a15 : UInt32) (a16 : UInt64)
    (a17 : UInt8) : UInt64 :=
  a1.toUInt64 + a2.toUInt64 + a3.toUInt64 + a4 +
  a5.toUInt64 + a6.toUInt64 + a7.toUInt64 + a8 +
  a9.toUInt64 + a10.toUInt64 + a11.toUInt64 + a12 +
  a13.toUInt64 + a14.toUInt64 + a15.toUInt64 + a16 +
  a17.toUInt64

def boxed17 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : Nat) : Nat :=
  a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13+a14+a15+a16+a17

@[extern "c_interop_run"]
opaque cInteropRun (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : IO String

def main : IO Unit := do
  let res ← cInteropRun boxed17
  IO.println res
EOF

cat >"$WORK/src/c_interop_helper.c" <<'EOF'
#include <lean/lean.h>
#include <stdio.h>
#include <stdint.h>

extern uint64_t my_scalar_u64;
extern uint8_t my_scalar_u8;
extern lean_obj_res my_zero_io(void);
extern uint64_t my_unboxed17(
    uint8_t, uint16_t, uint32_t, uint64_t,
    uint8_t, uint16_t, uint32_t, uint64_t,
    uint8_t, uint16_t, uint32_t, uint64_t,
    uint8_t, uint16_t, uint32_t, uint64_t,
    uint8_t);

LEAN_EXPORT lean_obj_res c_interop_run(lean_obj_arg f) {
    lean_obj_res io_res = my_zero_io();
    uint32_t io_val = lean_unbox_uint32(lean_io_result_get_value(io_res));
    lean_dec_ref(io_res);

    uint64_t u17 = my_unboxed17(1,2,3,4, 5,6,7,8, 9,10,11,12, 13,14,15,16, 17);

    lean_object *args[17];
    for (unsigned i = 0; i < 17; i++) args[i] = lean_box(i + 1);
    lean_obj_res b17 = lean_apply_n(f, 17, args);
    size_t b17_val = lean_unbox(b17);
    lean_dec(b17);

    // Cross-boundary alloc & free at 512, 1024, 2048 bytes
    lean_object *o1 = lean_alloc_small_object(512);
    lean_set_st_header(o1, 0, 0);
    lean_dec_ref(o1);
    lean_object *o2 = lean_alloc_small_object(1024);
    lean_set_st_header(o2, 0, 0);
    lean_dec_ref(o2);
    lean_object *o3 = lean_alloc_small_object(2048);
    lean_set_st_header(o3, 0, 0);
    lean_dec_ref(o3);

    char buf[256];
    snprintf(buf, sizeof(buf), "u64=%llx u8=%x io=%u u17=%llu b17=%zu",
             (unsigned long long)my_scalar_u64, (unsigned)my_scalar_u8,
             io_val, (unsigned long long)u17, b17_val);
    return lean_io_result_mk_ok(lean_mk_string(buf));
}
EOF

cc -O3 -I "$STOCK/include" -c "$WORK/src/c_interop_helper.c" -o "$WORK/out/c_interop_helper.o"
compile_lean_ir CInterop
build_stock CInterop 0 0 "$WORK/out/c_interop_helper.o"
"$BIN" --root CInterop --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --extra "$WORK/out/c_interop_helper.o" \
  --cache "$CACHE" --out "$WORK/out/CInterop.llvm" >/dev/null
run_and_compare CInterop "$WORK/out/CInterop.stock" "$WORK/out/CInterop.llvm"

# ==============================================================================
# 3. MultiMod: multi-module cross-object @t_ and 17-arg tailcc calls, static
#    ground non-closed def + absolute heartbeats, dotted names, scalar inits,
#    initializer order, and package-prefixed (`lp_<pkg>_*`) modules.
# ==============================================================================
cat >"$WORK/src/ModA.lean" <<'EOF'
def table : Array Nat := #[1, 2, 3, 4]

def «dot.name» (x : Nat) : Nat := x + 7

infixl:65 " .+. " => fun (a b : Nat) => a + b + 1

def helper (n : Nat) : Nat := n * 3 + 1

def wideSum17
    (n : Nat)
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Nat) : Nat :=
  match n with
  | 0 => a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13+a14+a15+a16
  | k + 1 => wideSum17 k (a1+1) a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16

initialize
  IO.println "init-1-regular"

builtin_initialize
  IO.println "init-2-builtin"

initialize
  IO.println "init-3-regular"

initialize gU8 : UInt8 ← pure 0x5A
initialize gU16 : UInt16 ← pure 0x1234
initialize gU32 : UInt32 ← pure 0x89ABCDEF
initialize gU64 : UInt64 ← pure 0x1122334455667788
initialize gUSize : USize ← pure 0x4242
initialize gF64 : Float ← pure 3.25
initialize gF32 : Float32 ← pure 1.5

def mkInitU8 : IO UInt8 := pure 0xA5
def mkInitU16 : IO UInt16 := pure 0x4321
def mkInitU32 : IO UInt32 := pure 0xCAFEBABE
def mkInitU64 : IO UInt64 := pure 0x8877665544332211
def mkInitUSize : IO USize := pure 0x2424
def mkInitF64 : IO Float := pure (-2.75)
def mkInitF32 : IO Float32 := pure (-0.5)

@[init mkInitU8] opaque aU8 : UInt8
@[init mkInitU16] opaque aU16 : UInt16
@[init mkInitU32] opaque aU32 : UInt32
@[init mkInitU64] opaque aU64 : UInt64
@[init mkInitUSize] opaque aUSize : USize
@[init mkInitF64] opaque aF64 : Float
@[init mkInitF32] opaque aF32 : Float32
EOF

cat >"$WORK/src/ModB.lean" <<'EOF'
import ModA

def localTable : Array Nat := #[10, 20, 30]

def main : IO Unit := do
  let hb0 ← IO.getNumHeartbeats
  IO.println s!"hb_abs={hb0} table={table} localTable={localTable}"
  IO.println s!"helper={helper 13} dot={«dot.name» 5} op={10 .+. 20}"
  IO.println s!"wide17={wideSum17 50 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16}"
  IO.println s!"init_g={gU8},{gU16},{gU32},{gU64},{gUSize},{gF64},{gF32}"
  IO.println s!"init_a={aU8},{aU16},{aU32},{aU64},{aUSize},{aF64},{aF32}"
EOF

compile_lean_ir ModA
compile_lean_ir ModB
build_stock ModB 0 0 "$WORK/out/ModA.c"
"$BIN" --root ModB --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/ModB.llvm" >/dev/null
run_and_compare MultiMod "$WORK/out/ModB.stock" "$WORK/out/ModB.llvm"

# Package-prefixed modules (`lp_mypkg_*`) via `--setup` JSON
cat >"$WORK/src/PkgA.lean" <<'EOF'
def pkgAdd (a b : Nat) : Nat := a + b + 100
def «pkg.dot» (x : Nat) : Nat := x * 2
EOF

cat >"$WORK/src/PkgMain.lean" <<'EOF'
import PkgA

def main : IO Unit := do
  IO.println s!"pkg={pkgAdd 3 4} dot={«pkg.dot» 21}"
EOF

cat >"$WORK/out/PkgA.setup.json" <<EOF
{"name":"PkgA","package":"mypkg","isModule":false,"imports":null,"importArts":{},"dynlibs":[],"plugins":[],"options":{}}
EOF
cat >"$WORK/out/PkgMain.setup.json" <<EOF
{"name":"PkgMain","package":"mypkg","isModule":false,"imports":null,"importArts":{},"dynlibs":[],"plugins":[],"options":{}}
EOF

compile_lean_ir PkgA --setup "$WORK/out/PkgA.setup.json"
compile_lean_ir PkgMain --setup "$WORK/out/PkgMain.setup.json"
build_stock PkgMain 0 1 "$WORK/out/PkgA.c"
"$BIN" --root PkgMain --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --support-interpreter \
  --cache "$CACHE" --out "$WORK/out/PkgMain.llvm" >/dev/null
nm -D "$WORK/out/PkgMain.llvm" > "$WORK/out/PkgMain.dynsyms"
for sym in initialize_mypkg_PkgA initialize_mypkg_PkgMain lp_mypkg_pkgAdd lp_mypkg_pkg_x2edot; do
  if ! grep -q " $sym\$" "$WORK/out/PkgMain.dynsyms"; then
    echo "FAIL [PkgMain]: expected dynamic symbol $sym in PkgMain.llvm" >&2
    FAILS=$((FAILS + 1))
  fi
done
run_and_compare PkgMain "$WORK/out/PkgMain.stock" "$WORK/out/PkgMain.llvm"

# ==============================================================================
# 4. MetaMod: `module` files with `meta import Lean` (runtime_initialize_* /
#    meta_initialize_*, verifying binary links without libLean.a / lean_initialize)
# ==============================================================================
cat >"$WORK/src/MetaMod.lean" <<'EOF'
module

meta import Lean

public def runtimeVal (n : Nat) : Nat := n * 7 + 3

meta def metaOnlyName : Lean.Name := `MetaMod.secret
EOF

cat >"$WORK/src/MetaMain.lean" <<'EOF'
module

public import MetaMod
meta import Lean

public def main : IO Unit := do
  IO.println s!"meta_mod={runtimeVal 6}"
EOF

compile_lean_ir MetaMod
compile_lean_ir MetaMain
build_stock MetaMain 0 0 "$WORK/out/MetaMod.c"
"$BIN" --root MetaMain --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/MetaMain.llvm" >/dev/null
nm "$WORK/out/MetaMain.llvm" > "$WORK/out/MetaMain.syms"
if grep -qE " [TtUu] lean_initialize$" "$WORK/out/MetaMain.syms"; then
  echo "FAIL [MetaMod]: MetaMain.llvm linked lean_initialize despite meta-only Lean import" >&2
  FAILS=$((FAILS + 1))
fi
run_and_compare MetaMod "$WORK/out/MetaMain.stock" "$WORK/out/MetaMain.llvm"

# ==============================================================================
# 5. LeanKernelElab: Lean-importing program (kernel, importModules, mkCasesOn,
#    instantiateMVars with delayed assignments, Expr externs)
# ==============================================================================
cat >"$WORK/src/LeanKernelElab.lean" <<'EOF'
import Lean

open Lean

def testExprExterns : IO Unit := do
  let e1 := Expr.app (Expr.app (Expr.bvar 0) (Expr.bvar 1)) (Expr.app (Expr.bvar 2) (Expr.bvar 3))
  let e2 := Expr.app (Expr.app (Expr.bvar 0) (Expr.bvar 1)) (Expr.app (Expr.bvar 2) (Expr.bvar 3))
  let hb0 ← IO.getNumHeartbeats
  let eqv := Expr.eqv e1 e2
  let hb1 ← IO.getNumHeartbeats
  let eq := Expr.equal e1 e2
  let lt := Expr.lt (Expr.bvar 0) (Expr.bvar 1)
  let inst := (Expr.app (Expr.bvar 0) (Expr.bvar 1)).instantiate #[Expr.const `A [], Expr.const `B []]
  let abs := inst.abstract #[Expr.const `A []]
  let found := e1.find? (· == Expr.bvar 2)
  let repl := e1.replace fun e => if e == Expr.bvar 3 then some (Expr.const `X []) else none
  IO.println s!"expr: eqv={eqv} eq={eq} lt={lt} hb={hb1 - hb0} hasLoose={e1.hasLooseBVars} inst={inst} abs={abs} found={found.isSome} repl={repl}"

def unwrapKernel {α : Type} : Except Kernel.Exception α → IO α
  | .ok a => pure a
  | .error _ => throw <| IO.userError "kernel exception"

def testEmptyEnvAndDecls : IO Unit := do
  let env ← mkEmptyEnvironment
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.axiomDecl {
    name := `MyAx, levelParams := [], type := .sort .one, isUnsafe := false
  }) none
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.inductDecl [] 0 [{
    name := `MyNat, type := .sort .one,
    ctors := [
      { name := `MyNat.zero, type := .const `MyNat [] },
      { name := `MyNat.succ, type := .forallE `n (.const `MyNat []) (.const `MyNat []) .default }
    ]
  }] false) none
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.defnDecl {
    name := `MyId, levelParams := [],
    type := .forallE `x (.const `MyNat []) (.const `MyNat []) .default,
    value := .lam `x (.const `MyNat []) (.bvar 0) .default,
    hints := .abbrev, safety := .safe
  }) none
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.axiomDecl {
    name := `MyProp, levelParams := [], type := .sort .zero, isUnsafe := false
  }) none
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.thmDecl {
    name := `MyThm, levelParams := [],
    type := .forallE `x (.const `MyProp []) (.const `MyProp []) .default,
    value := .lam `x (.const `MyProp []) (.bvar 0) .default
  }) none
  let recTy := (env.find? `MyNat.rec).map (·.type)
  let casesEnv ← unwrapKernel <| env.addDeclCore 0 0 (.defnDecl {
    name := `MyZero, levelParams := [], type := .const `MyNat [], value := .const `MyNat.zero [],
    hints := .regular 1, safety := .safe
  }) none
  let ty ← unwrapKernel <| Kernel.check casesEnv {} (.app (.const `MyId []) (.const `MyZero []))
  let w ← unwrapKernel <| Kernel.whnf casesEnv {} (.app (.const `MyId []) (.const `MyZero []))
  let deq ← unwrapKernel <| Kernel.isDefEq casesEnv {} (.app (.const `MyId []) (.const `MyZero [])) (.const `MyZero [])
  IO.println s!"kernel: rec={recTy.isSome} check={ty} whnf={w} deq={deq}"

def testImportedAndMeta : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init.Data.Nat.Basic }] {}
  -- 1. Check Nat literal & Quot in imported env
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.defnDecl {
    name := `TestLit, levelParams := [],
    type := .const `Nat [],
    value := .lit (.natVal 42),
    hints := .regular 1, safety := .safe
  }) none
  -- 2. Check mkCasesOn & instantiateMVars with delayed assignment in MetaM
  let (_, _) ← (Meta.MetaM.run' do
    let m1 ← Meta.mkFreshExprMVar (some (.const `Nat []))
    let m2 ← Meta.mkFreshExprMVar (some (.const `Nat []))
    let fvarId : FVarId := { name := `fv1 }
    assignDelayedMVar m1.mvarId! #[Expr.fvar fvarId] m2.mvarId!
    m2.mvarId!.assign (Expr.app (.const `Nat.succ []) (Expr.fvar fvarId))
    let e ← instantiateMVars (.lam `x (.const `Nat []) (m1.instantiate1 (.bvar 0)) .default)
    IO.println s!"mvar={e}"
    let ci := (← getEnv).find? `Nat.casesOn
    IO.println s!"casesOn={ci.isSome} lit={(← getEnv).find? `TestLit |>.isSome}"
  ).toIO { fileName := "test", fileMap := default } { env }

def main : IO Unit := do
  testExprExterns
  testEmptyEnvAndDecls
  testImportedAndMeta
EOF

compile_lean_ir LeanKernelElab
build_stock LeanKernelElab 1 0
"$BIN" --root LeanKernelElab --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/LeanKernelElab.llvm" >/dev/null
run_and_compare LeanKernelElab "$WORK/out/LeanKernelElab.stock" "$WORK/out/LeanKernelElab.llvm"

# ==============================================================================
# 6. InterpElab: --support-interpreter elaborating a Lean file with #eval that
#    calls native symbols (including a dotted name) compiled by our emitter
# ==============================================================================
cat >"$WORK/src/InterpHelper.lean" <<'EOF'
initialize hitRef : IO.Ref Nat ← IO.mkRef 0

def bumpNative (n : Nat) : IO Nat := do
  hitRef.modify (· + n)
  hitRef.get

def «interp.dot» (x : Nat) : Nat := x + 99
EOF

cat >"$WORK/src/InterpElab.lean" <<'EOF'
import Lean
import InterpHelper

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let before ← bumpNative 10
  let src := "import InterpHelper\ndef double (n : Nat) : Nat := n + n\n#eval double 21\n#eval bumpNative 5\n#eval «interp.dot» 1\ntheorem t : double 3 = 6 := rfl\n"
  let env? ← Elab.runFrontend src {} "inline.lean" `InlineTest
  let after ← hitRef.get
  IO.println s!"before={before} after={after} elab_ok={env?.isSome} has_t={(env?.bind (·.find? `t)).isSome}"
  if let some env := env? then
    let dbl ← IO.ofExcept <| unsafe env.evalConst (Nat → Nat) {} `double
    IO.println s!"evalConst={dbl 21}"
EOF

compile_lean_ir InterpHelper
compile_lean_ir InterpElab
build_stock InterpElab 1 1 "$WORK/out/InterpHelper.c"
"$BIN" --root InterpElab --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --support-interpreter \
  --cache "$CACHE" --out "$WORK/out/InterpElab.llvm" >/dev/null
run_and_compare InterpElab "$WORK/out/InterpElab.stock" "$WORK/out/InterpElab.llvm"

# ==============================================================================
# 7. StackProbe: deep recursion on a task thread through a function with a > 4 KB
#    stack frame must hit the guard page via inline stack probes and report stack
#    overflow cleanly, matching stock `-fstack-clash-protection`.
# ==============================================================================
python3 - "$WORK/src/StackProbe.lean" <<'PY'
import sys
# 600 live UInt64 locals across a non-tail recursive call force a > 4800-byte stack frame
# (> one 4 KB guard page). Without `"probe-stack"="inline-asm"`, a task thread's single guard
# page can be stepped over instead of triggering stock's stack-overflow handler.
n = 600
lines = [
    "set_option maxRecDepth 2000",
    "set_option maxHeartbeats 800000",
    "@[noinline] def mix (x : UInt64) : UInt64 := x * 6364136223846793005 + 1",
    "@[noinline] def combine (r v : UInt64) : UInt64 := (r ^^^ v) * 3 + 1",
    "",
    "partial def bigFrameRecurse (k : Nat) (x : UInt64) : UInt64 :=",
    "  if k == 0 then x",
    "  else",
    "    let v0 := mix x",
]
for i in range(1, n):
    lines.append(f"    let v{i} := mix (v{i-1} + {i})")
lines.append(f"    let r := bigFrameRecurse (k - 1) v{n-1}")
for i in range(n):
    lines.append(f"    let r := combine r v{i}")
lines += [
    "    r",
    "",
    "def main : IO Unit := do",
    "  let t := Task.spawn fun _ => bigFrameRecurse 1000000 1",
    "  IO.println t.get",
]
open(sys.argv[1], "w").write("\n".join(lines) + "\n")
PY

compile_lean_ir StackProbe
build_stock StackProbe 0 0
"$BIN" --root StackProbe --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/StackProbe.llvm" >/dev/null
set +e
"$WORK/out/StackProbe.stock" >"$WORK/out/StackProbe.stock.out" 2>"$WORK/out/StackProbe.stock.err"
sp_src=$?
"$WORK/out/StackProbe.llvm" >"$WORK/out/StackProbe.llvm.out" 2>"$WORK/out/StackProbe.llvm.err"
sp_lrc=$?
set -e
if [ "$sp_src" -eq 0 ] || [ "$sp_lrc" -eq 0 ] || [ "$sp_src" -ne "$sp_lrc" ]; then
  echo "FAIL [StackProbe]: rc stock=$sp_src llvm=$sp_lrc" >&2
  cat "$WORK/out/StackProbe.stock.err" "$WORK/out/StackProbe.llvm.err" >&2
  FAILS=$((FAILS + 1))
elif ! grep -Fq "Stack overflow detected" "$WORK/out/StackProbe.stock.err" || ! grep -Fq "Stack overflow detected" "$WORK/out/StackProbe.llvm.err"; then
  echo "FAIL [StackProbe]: missing 'Stack overflow detected' message" >&2
  echo "--- stock stderr ---" >&2; cat "$WORK/out/StackProbe.stock.err" >&2
  echo "--- llvm stderr ---" >&2; cat "$WORK/out/StackProbe.llvm.err" >&2
  FAILS=$((FAILS + 1))
else
  echo "PASS [StackProbe] (rc=$sp_lrc, stack overflow detected on task thread)"
fi

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS CONFORMANCE SUITE(S) FAILED" >&2
  exit 1
fi

# ==============================================================================
# 8. BorrowWorkers: cross-module borrowed-argument specialization safety &
#    exact IO.getNumHeartbeats parity vs stock Lean across derived equality,
#    200k-depth mutual tail recursion, repeated aliasing, nested projections,
#    borrowing getters, exclusivity counterexamples (no @b_* emitted), and
#    saturated PAP captures.
# ==============================================================================
cat >"$WORK/src/BorrowModA.lean" <<'EOF'
structure BoxPair where
  a : String
  xs : List String
  deriving DecidableEq, Inhabited

structure WrapArr where
  arr : Array Nat
  tag : Nat

@[noinline]
def cmpPair (x y : BoxPair) : Bool :=
  decide (x = y)

@[noinline]
def findMatch (target : BoxPair) (xs : List BoxPair) : Option BoxPair :=
  xs.find? (fun e => cmpPair target e)

mutual
  @[noinline]
  def mutEven (n : Nat) (x y : BoxPair) : Bool :=
    match n with
    | 0 => cmpPair x y
    | k + 1 => mutOdd k x y

  @[noinline]
  def mutOdd (n : Nat) (x y : BoxPair) : Bool :=
    match n with
    | 0 => !cmpPair x y
    | k + 1 => mutEven k x y
end

@[noinline]
def touchRepeated (x y : BoxPair) : Bool :=
  cmpPair x y && cmpPair y x

@[noinline]
def nestedProjKeep (p : BoxPair) : Bool × BoxPair :=
  let b := cmpPair p p
  (b, p)

@[noinline]
def testBorrowingGetter (arr : Array BoxPair) (h : 0 < arr.size) : Array BoxPair :=
  let elem := arr[0]
  let b := cmpPair elem elem
  let arr2 := arr.push elem
  if b then arr2 else arr

@[noinline]
unsafe def exclCheckBeforeDropImpl (x : BoxPair) (y : @& BoxPair) : Bool :=
  let excl := isExclusiveUnsafe y
  excl && x.a == y.a

@[implemented_by exclCheckBeforeDropImpl]
def exclCheckBeforeDrop (x : BoxPair) (y : @& BoxPair) : Bool :=
  x.a == y.a

@[noinline]
def aliasArrayPush (x y : Array Nat) : Array Nat :=
  let _ := x.size == y.size
  y.push 42

@[noinline]
def aliasWrapArr (old : Array Nat) (w : WrapArr) (v : Nat) : Array Nat :=
  let _ := old.size == w.arr.size
  w.arr.push v

@[noinline]
def applyOnce (f : BoxPair → Bool) (x : BoxPair) : Bool := f x

@[noinline]
def applyTwice (f : BoxPair → Bool) (x y : BoxPair) : Bool := f x && f y
EOF

cat >"$WORK/src/BorrowWorkers.lean" <<'EOF'
import BorrowModA

@[noinline]
def mkPair (i : Nat) : BoxPair :=
  BoxPair.mk s!"alpha_{i}" [s!"beta_{i}"]

def runCase (label : String) (act : IO String) : IO Unit := do
  let h0 ← IO.getNumHeartbeats
  let res ← act
  let h1 ← IO.getNumHeartbeats
  IO.println s!"{label}: {res} (hb={h1 - h0})"

def cmpLoop : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let p := mkPair i
    let q := mkPair i
    let r := mkPair (i + 1)
    let acc' := if cmpPair p q && !cmpPair p r then acc + 1 else acc
    cmpLoop i acc'

def main : IO Unit := do
  runCase "cmpPair" do
    pure (toString (cmpLoop 5 0))

  runCase "mutRec200k" do
    let p := mkPair 7
    let q := mkPair 7
    let r1 := mutEven 200000 p q
    let r2 := mutOdd 200000 p q
    pure s!"{r1},{r2}"

  runCase "repeatedAlias" do
    let p := mkPair 42
    let b := touchRepeated p p
    pure s!"{b}:{p.a}:{p.xs}"

  runCase "nestedProj" do
    let p := mkPair 5
    let (b, p2) := nestedProjKeep p
    pure s!"{b}:{p2.a}:{p2.xs}"

  runCase "borrowGetter" do
    let arr := #[BoxPair.mk "hit" ["v0"], mkPair 1]
    let out := testBorrowingGetter arr (by decide)
    pure s!"{out.size}:{out[out.size - 1]!.a}"

  runCase "exclCheckBeforeDrop" do
    let a := mkPair 11
    let b := mkPair 11
    let r1 := exclCheckBeforeDrop a b
    let c := mkPair 12
    let r2 := exclCheckBeforeDrop c c
    pure s!"{r1},{r2}"

  runCase "aliasArrayPush" do
    let a := Array.replicate 100 1
    let out1 := aliasArrayPush a a
    let b := Array.replicate 100 2
    let c := Array.replicate 100 3
    let out2 := aliasArrayPush b c
    pure s!"{out1.size},{out2.size}"

  runCase "aliasWrapArr" do
    let a := Array.replicate 100 4
    let w := WrapArr.mk a 1
    let out1 := aliasWrapArr a w 7
    let b := Array.replicate 100 5
    let d := Array.replicate 100 6
    let w2 := WrapArr.mk d 2
    let out2 := aliasWrapArr b w2 8
    pure s!"{out1.size},{out2.size}"

  runCase "papCap" do
    let t := mkPair 9
    let p1 := mkPair 9
    let p2 := mkPair 10
    let clExcl := cmpPair t
    let r1 := applyOnce clExcl p1
    let clShared := cmpPair t
    let r2 := applyTwice clShared p1 p2
    let xs := [mkPair 1, mkPair 2, mkPair 9, mkPair 3]
    let found := (findMatch t xs).map (·.xs)
    pure s!"{r1},{r2},{found}"
EOF

compile_lean_ir BorrowModA
compile_lean_ir BorrowWorkers
build_stock BorrowWorkers 0 0 "$WORK/out/BorrowModA.c"
"$BIN" --root BorrowWorkers --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/BorrowWorkers.llvm" >/dev/null
nm "$WORK/out/BorrowWorkers.llvm" >"$WORK/out/BorrowWorkers.syms"
if ! grep -qE ' b_0_3_.*cmpPair' "$WORK/out/BorrowWorkers.syms"; then
  echo "FAIL [BorrowWorkers]: expected @b_0_3_*cmpPair worker symbol" >&2
  FAILS=$((FAILS + 1))
elif grep -qE ' b_[0-9a-f]+_[0-9a-f]+_.*(exclCheckBeforeDrop|aliasArrayPush|aliasWrapArr)' "$WORK/out/BorrowWorkers.syms"; then
  echo "FAIL [BorrowWorkers]: exclusivity-testing function unexpectedly emitted a @b_* worker" >&2
  FAILS=$((FAILS + 1))
else
  run_and_compare BorrowWorkers "$WORK/out/BorrowWorkers.stock" "$WORK/out/BorrowWorkers.llvm"
fi

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS CONFORMANCE SUITE(S) FAILED" >&2
  exit 1
fi

# ==============================================================================
# 9. FlatLoopState: intra-module loop-state flattening across multi-mut `for`
#    loops (nested MProd + Box(UInt64) + field swap, ByteArray x UInt32, paired
#    Array in-place exclusivity, 4-UInt32 scalar struct, early break, big-Nat
#    range, and 0-iteration parameter wrapper). Checks exact output parity,
#    determinism, and hb_llvm <= hb_stock on 0/1/N iterations (and strictly <
#    stock on multi-iteration loops).
# ==============================================================================
cat >"$WORK/src/FlatLoopTest.lean" <<'EOF'
structure Ext4 where
  a0 : UInt32
  a1 : UInt32
  a2 : UInt32
  a3 : UInt32

@[noinline]
def gcdFor (rounds : Nat) (a b : UInt64) (f0 g0 f1 g1 : Int64) :
    UInt64 × UInt64 × Int64 × Int64 × Int64 × Int64 := Id.run do
  let mut a := a
  let mut b := b
  let mut f0 := f0
  let mut g0 := g0
  let mut f1 := f1
  let mut g1 := g1
  for _ in [:rounds] do
    if a &&& 1 == 0 then
      a := a >>> 1
      f1 := f1 * 2
      g1 := g1 * 2
    else if a < b then
      let a' := (b - a) >>> 1
      let b' := a
      let f0' := f1 - f0
      let g0' := g1 - g0
      let f1' := f0 * 2
      let g1' := g0 * 2
      a := a'; b := b'; f0 := f0'; g0 := g0'; f1 := f1'; g1 := g1'
    else
      a := (a - b) >>> 1
      f0 := f0 - f1
      g0 := g0 - g1
      f1 := f1 * 2
      g1 := g1 * 2
  return (a, b, f0, g0, f1, g1)

@[noinline]
def scanFor (s : @& ByteArray) (out : ByteArray) (acc : UInt32) (k rem : Nat) :
    ByteArray × UInt32 := Id.run do
  let mut out := out
  let mut acc := acc
  for j in [k : k + rem] do
    if j < out.size then
      out := out.set! j acc.toUInt8
    if j < s.size then
      acc := acc + (s.get! j).toUInt32 + 1
  return (out, acc)

@[noinline]
def pairArrayFor (n : Nat) (a b : Array UInt32) : Array UInt32 × Array UInt32 := Id.run do
  let mut a := a
  let mut b := b
  for j in [:n] do
    let u := a.getD j 0
    let v := b.getD j 0
    a := a.set! j (u + v)
    b := b.set! j (u ^^^ v)
  return (a, b)

@[noinline]
def ext4For (n : Nat) (init : Ext4) : Ext4 := Id.run do
  let mut e := init
  for j in [:n] do
    let x := j.toUInt32
    e := { a0 := e.a0 + e.a1 + x, a1 := e.a1 + 3, a2 := e.a2 ^^^ x, a3 := e.a3 + e.a2 }
  return e

@[noinline]
def breakFor (n stopAt : Nat) (x0 y0 : UInt64) : UInt64 × UInt64 := Id.run do
  let mut x := x0
  let mut y := y0
  for j in [:n] do
    if j == stopAt then
      break
    x := x + j.toUInt64 + 1
    y := y ^^^ (x * 3)
  return (x, y)

@[noinline]
def bigNatFor (base : Nat) (n : Nat) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := 1
  let mut b : UInt64 := 2
  for j in [base : base + n] do
    a := a + (j % 97).toUInt64
    b := b ^^^ a
  return (a, b)

@[noinline]
def foldPairLoop (s : Nat × Nat) : List Nat → Nat × Nat
  | [] => s
  | x :: xs => foldPairLoop (s.1 + x, s.2 + 1) xs

@[noinline]
def foldPairWrapper (s : Nat × Nat) (xs : List Nat) : Nat × Nat :=
  foldPairLoop s xs

@[noinline]
def whileFourU64 (n : Nat) (s0 : UInt64) : UInt64 := Id.run do
  let mut v1 := s0 + 1
  let mut v2 := s0 + 2
  let mut v3 := s0 + 3
  let mut v4 := s0 + 4
  let mut i := 0
  while i < n do
    let k := i.toUInt64
    v1 := (v1 + k * (7 : UInt64)) ^^^ (v1 >>> 5)
    v2 := (v2 + k * (11 : UInt64)) ^^^ (v2 >>> 7)
    v3 := (v3 + k * (13 : UInt64)) ^^^ (v3 >>> 9)
    v4 := (v4 + k * (17 : UInt64)) ^^^ (v4 >>> 11)
    i := i + 1
  return v1 ^^^ v2 ^^^ v3 ^^^ v4

def runCase (label : String) (act : Unit → String) : IO Unit := do
  let h0 ← IO.getNumHeartbeats
  let res := act ()
  let h1 ← IO.getNumHeartbeats
  IO.println s!"{label}|{res}|{h1 - h0}"

def main : IO Unit := do
  for rounds in [0, 1, 31] do
    runCase s!"gcd_{rounds}" fun _ =>
      let (a, b, f0, g0, f1, g1) := gcdFor rounds 1000001 3 1 0 0 1
      s!"{a},{b},{f0},{g0},{f1},{g1}"

  let s := ByteArray.mk (Array.replicate 64 5)
  for rem in [0, 1, 64] do
    runCase s!"scan_{rem}" fun _ =>
      let out := ByteArray.mk (Array.replicate 64 0)
      let (o, a) := scanFor s out 7 0 rem
      s!"{a},{o.get! 0},{o.get! 63}"

  for n in [0, 1, 32] do
    runCase s!"pair_{n}" fun _ =>
      let a := Array.replicate 32 (3 : UInt32)
      let b := Array.replicate 32 (5 : UInt32)
      let (a', b') := pairArrayFor n a b
      s!"{a'.getD 0 0},{a'.getD 31 0},{b'.getD 0 0},{b'.getD 31 0}"

  for n in [0, 1, 40] do
    runCase s!"ext4_{n}" fun _ =>
      let e := ext4For n { a0 := 1, a1 := 2, a2 := 3, a3 := 4 }
      s!"{e.a0},{e.a1},{e.a2},{e.a3}"

  for (n, stopAt) in [(0, 10), (1, 10), (20, 7), (20, 100)] do
    runCase s!"break_{n}_{stopAt}" fun _ =>
      let (x, y) := breakFor n stopAt 11 22
      s!"{x},{y}"

  let bigBase : Nat := 1 <<< 80
  for n in [0, 1, 16] do
    runCase s!"bignat_{n}" fun _ =>
      let (a, b) := bigNatFor bigBase n
      s!"{a},{b}"

  runCase "wrapper_0" fun _ =>
    let p : Nat × Nat := (10, 20)
    let r := foldPairWrapper p []
    s!"{r.1},{r.2}"

  for n in [0, 1, 32] do
    runCase s!"while4_{n}" fun _ =>
      let r := whileFourU64 n 99
      s!"{r}"
EOF

compile_lean_ir FlatLoopTest
build_stock FlatLoopTest 0 0
"$BIN" --root FlatLoopTest --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/FlatLoopTest.llvm" >/dev/null
"$WORK/out/FlatLoopTest.stock" >"$WORK/out/FlatLoopTest.stock.out"
"$WORK/out/FlatLoopTest.llvm" >"$WORK/out/FlatLoopTest.llvm.out1"
"$WORK/out/FlatLoopTest.llvm" >"$WORK/out/FlatLoopTest.llvm.out2"
if ! diff -u "$WORK/out/FlatLoopTest.llvm.out1" "$WORK/out/FlatLoopTest.llvm.out2" >/dev/null; then
  echo "FAIL [FlatLoopState]: non-deterministic output/heartbeats across two runs" >&2
  FAILS=$((FAILS + 1))
elif ! python3 - "$WORK/out/FlatLoopTest.stock.out" "$WORK/out/FlatLoopTest.llvm.out1" <<'PY'
import sys
stock = [l.strip().split("|") for l in open(sys.argv[1]) if l.strip()]
llvm = [l.strip().split("|") for l in open(sys.argv[2]) if l.strip()]
assert len(stock) == len(llvm), f"line count mismatch {len(stock)} vs {len(llvm)}"
strictly_fewer = {"gcd_31", "scan_64", "ext4_40", "break_20_7", "break_20_100", "while4_32"}
strongly_fewer = {"gcd_31", "break_20_7", "break_20_100", "while4_32"}
for (ls, rs, hs), (ll, rl, hl) in zip(stock, llvm):
    assert ls == ll, f"label mismatch {ls} vs {ll}"
    assert rs == rl, f"result mismatch on {ls}: stock={rs!r} llvm={rl!r}"
    hs_i, hl_i = int(hs), int(hl)
    assert hl_i <= hs_i, f"heartbeat regression on {ls}: stock={hs_i} llvm={hl_i}"
    if ls in strictly_fewer:
        assert hl_i < hs_i, f"expected strictly fewer heartbeats on {ls}: stock={hs_i} llvm={hl_i}"
    if ls in strongly_fewer:
        assert hl_i * 4 < hs_i, f"expected >4x fewer heartbeats on {ls}: stock={hs_i} llvm={hl_i}"
print("FlatLoopState checked", len(stock), "cases (all results exact, all hb_llvm <= hb_stock, hot loops strictly <)")
PY
then
  echo "FAIL [FlatLoopState]: result or heartbeat check failed" >&2
  FAILS=$((FAILS + 1))
else
  echo "PASS [FlatLoopState]"
fi

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS CONFORMANCE SUITE(S) FAILED" >&2
  exit 1
fi

# Exhaustive FlatBaseWorld parity check over the entire stock base set (Init/Std/Lean/Lake).
"$BIN" --verify-flat-base --search "$STOCK_LIB"
echo "ALL 9 CONFORMANCE SUITES PASSED"
