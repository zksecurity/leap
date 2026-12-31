#!/usr/bin/env bash
# End-to-end regression suite for `bin/leanchecker` (#1003), comparing Leap's `leanchecker`
# against stock Lean's `leanchecker` on valid modules, tampered `.olean` files,
# default-mode import record invalidation, `--fresh`, `--from-export`, and all-or-nothing
# release core fallback.
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/.." && pwd)
LEAP_ELAB=$(readlink -f "${1:-${CARGO_TARGET_DIR:-$HERE/target}/release/leap-elab}")
TOOLCHAIN=$(tr -d ' \n\r' < "$HERE/lean-meta/lean-toolchain")
ELAN_TC_NAME=$(echo "$TOOLCHAIN" | sed 's|/|---|g; s|:|---|g; s|---|--|')
# Normalize elan toolchain dir name (`leanprover/lean4:v4.37.0` -> `leanprover--lean4---v4.37.0`).
ELAN_TC_NAME="${TOOLCHAIN//\//--}"
ELAN_TC_NAME="${ELAN_TC_NAME//:/---}"
STOCK_BIN="${ELAN_HOME:-$HOME/.elan}/toolchains/$ELAN_TC_NAME/bin"
STOCK_LIB="${ELAN_HOME:-$HOME/.elan}/toolchains/$ELAN_TC_NAME/lib/lean"

[ -x "$LEAP_ELAB" ] || { echo "missing leap-elab at $LEAP_ELAB" >&2; exit 1; }
[ -x "$STOCK_BIN/leanchecker" ] || { echo "missing stock leanchecker at $STOCK_BIN/leanchecker" >&2; exit 1; }

TMP=$(mktemp -d "${TMPDIR:-/tmp}/leanchecker-regress.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

mkdir -p "$TMP/bin" "$TMP/home"
ln -s "$LEAP_ELAB" "$TMP/bin/leanchecker"
LEAP_LC="$TMP/bin/leanchecker"
STOCK_LC="$STOCK_BIN/leanchecker"
# Stock's checker asks the `lean` on the path where its library is.
export PATH="$STOCK_BIN:$PATH"
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
LEAP_HOME="$TMP/home"

pass=0
fail=0
check() {
  local name="$1"; shift
  if "$@"; then
    echo "PASS: $name"
    pass=$((pass + 1))
  else
    echo "FAIL: $name" >&2
    fail=$((fail + 1))
  fi
}

# 1. --help mentions Leap's kernel.
help_out=$("$LEAP_LC" --help)
check "help-mentions-leap-kernel" grep -qi "leap's kernel" <<< "$help_out"

# 2. Build a multi-module project with stock Lean.
PROJ="$TMP/proj"
mkdir -p "$PROJ/Pkg"
printf '%s\n' "$TOOLCHAIN" > "$PROJ/lean-toolchain"
cat > "$PROJ/lakefile.toml" << 'EOF'
name = "pkg"
defaultTargets = ["Pkg"]
[[lean_lib]]
name = "Pkg"
globs = ["Pkg.+"]
EOF

cat > "$PROJ/Pkg/Base.lean" << 'EOF'
module
public inductive MyNat where
  | z : MyNat
  | s : MyNat → MyNat
public def unexp : Nat := 1
@[expose] public def exp : Nat := 2
private def priv : Nat := 3
public opaque opqProp : True := trivial
public theorem baseOk : exp = 2 := rfl
EOF

cat > "$PROJ/Pkg/Use.lean" << 'EOF'
module
public import Pkg.Base
public theorem useOk : exp = 2 := rfl
public unsafe def badUnsafe : Nat := unsafeCast ()
EOF

cat > "$PROJ/Pkg/UseAll.lean" << 'EOF'
module
import all Pkg.Base
theorem useUnexp : unexp = 1 := rfl
theorem usePriv : priv = 3 := rfl
EOF

cat > "$PROJ/Pkg/Legacy.lean" << 'EOF'
import Pkg.Base
theorem legUnexp : unexp = 1 := rfl
EOF

(cd "$PROJ" && "$STOCK_BIN/lake" build >"$TMP/lake.log" 2>&1) || { cat "$TMP/lake.log" >&2; exit 1; }
LP="$PROJ/.lake/build/lib/lean:$STOCK_LIB"

# Compare valid runs in default mode (with -v) and --fresh.
run_both_ok() {
  local label="$1"; shift
  local s_out s_err l_out l_err
  s_out=$(cd "$PROJ" && LEAN_PATH="$LP" "$STOCK_LC" "$@" 2>"$TMP/s.err") || { echo "$label: stock failed"; cat "$TMP/s.err"; return 1; }
  l_out=$(cd "$PROJ" && HOME="$LEAP_HOME" LEAN_PATH="$LP" "$LEAP_LC" "$@" 2>"$TMP/l.err") || { echo "$label: leap failed"; cat "$TMP/l.err"; return 1; }
  grep -q "leanchecker: using leap's kernel" "$TMP/l.err" || { echo "$label: missing stderr disclosure"; return 1; }
  return 0
}

check "default-all-targets" run_both_ok "default-all" Pkg.Base Pkg.Use Pkg.UseAll Pkg.Legacy
check "default-prefix-target" run_both_ok "default-prefix" Pkg
check "default-manifest-no-args" run_both_ok "default-manifest"
check "fresh-use-all" run_both_ok "fresh-use-all" --fresh Pkg.UseAll

# --fresh with multiple modules must fail on both.
check "fresh-multi-rejects" bash -c '
  cd "'"$PROJ"'"
  ! LEAN_PATH="'"$LP"'" "'"$STOCK_LC"'" --fresh Pkg >/dev/null 2>&1 &&
  ! HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$LP"'" "'"$LEAP_LC"'" --fresh Pkg >/dev/null 2>&1
'

# 3. Default mode checks both imports and targets from scratch every run without writing cache records.
rm -rf "$LEAP_HOME/.cache/leap/leanchecker"
run1_out=$(cd "$PROJ" && HOME="$LEAP_HOME" LEAN_PATH="$LP" "$LEAP_LC" -v Pkg.Use 2>"$TMP/r1.err")
check "default-first-run-rechecks-import" grep -q "rechecking import Pkg.Base" "$TMP/r1.err"
check "default-stdout-no-rechecking-import" bash -lc '! grep -q "rechecking import" <<< "'"$run1_out"'"'
check "default-first-run-replays-target" grep -q "replaying Pkg.Use" <<< "$run1_out"
check "default-writes-no-cache-records" test ! -e "$LEAP_HOME/.cache/leap/leanchecker"

run2_out=$(cd "$PROJ" && HOME="$LEAP_HOME" LEAN_PATH="$LP" "$LEAP_LC" -v Pkg.Use 2>"$TMP/r2.err")
check "default-second-run-still-rechecks-import" grep -q "rechecking import Pkg.Base" "$TMP/r2.err"
check "default-second-run-still-replays-target" grep -q "replaying Pkg.Use" <<< "$run2_out"

# 4. Craft tampered `.olean` files with stock Lean's `saveModuleDataParts` (bypassing the kernel).
TAMPER="$TMP/tamper"
mkdir -p "$TAMPER/lib/Tamper"
cat > "$TAMPER/craft.lean" << 'EOF'
import Lean
open Lean

def writeParts (base : System.FilePath) (parts : Array (OLeanLevel × ModuleData)) : IO Unit := do
  let pairs := parts.map fun (lvl, md) => (lvl.adjustFileName base, md)
  saveModuleDataParts `Tamper pairs

def mkBase (isMod : Bool) (imports : Array Import) (consts : Array ConstantInfo) : ModuleData :=
  { imports, extraConstNames := #[], constNames := consts.map (·.name), constants := consts, entries := #[], isModule := isMod }

def main (args : List String) : IO Unit := do
  let [outDir, baseOlean] := args | throw (IO.userError "bad args")
  let basePath : System.FilePath := baseOlean
  let parts ← readModuleDataParts #[basePath, OLeanLevel.server.adjustFileName basePath, OLeanLevel.private.adjustFileName basePath]
  if h : parts.size < 3 then throw (IO.userError "expected 3 olean parts") else
  let expMd := parts[0].1
  let srvMd := parts[1].1
  let privMd := parts[2].1

  -- (a) Wrong proof theorem: `badThm : True := Nat`
  let badThm : ConstantInfo := .thmInfo {
    name := `Tamper.badThm, levelParams := [], type := .const ``True [],
    value := .const ``Nat [], all := [`Tamper.badThm]
  }
  let mdWrongProof := mkBase false #[{ module := `Init.Prelude, importAll := true }] #[badThm]
  saveModuleDataParts `Tamper.WrongProof #[(System.FilePath.mk (outDir ++ "/Tamper/WrongProof.olean"), mdWrongProof)]

  -- (b) Tampered constructor (`MyNat.s` with wrong `numFields := 99` and another with wrong `cidx := 99`)
  let mut badCtorConsts := privMd.constants
  for i in [:badCtorConsts.size] do
    match badCtorConsts[i]! with
    | .ctorInfo v =>
      if v.name == `MyNat.s then
        badCtorConsts := badCtorConsts.set! i (.ctorInfo { v with numFields := 99 })
    | _ => pure ()
  let mdBadCtor := { privMd with constants := badCtorConsts, isModule := false }
  saveModuleDataParts `Tamper.BadCtor #[(System.FilePath.mk (outDir ++ "/Tamper/BadCtor.olean"), mdBadCtor)]

  let mut badCtorIdxConsts := privMd.constants
  for i in [:badCtorIdxConsts.size] do
    match badCtorIdxConsts[i]! with
    | .ctorInfo v =>
      if v.name == `MyNat.s then
        badCtorIdxConsts := badCtorIdxConsts.set! i (.ctorInfo { v with cidx := 99 })
    | _ => pure ()
  let mdBadCtorIdx := { privMd with constants := badCtorIdxConsts, isModule := false }
  saveModuleDataParts `Tamper.BadCtorIdx #[(System.FilePath.mk (outDir ++ "/Tamper/BadCtorIdx.olean"), mdBadCtorIdx)]

  -- (c) Tampered recursor (`MyNat.rec` with wrong `k := true`)
  let mut badRecConsts := privMd.constants
  for i in [:badRecConsts.size] do
    match badRecConsts[i]! with
    | .recInfo v =>
      if v.name == `MyNat.rec then
        badRecConsts := badRecConsts.set! i (.recInfo { v with k := true })
    | _ => pure ()
  let mdBadRec := { privMd with constants := badRecConsts, isModule := false }
  saveModuleDataParts `Tamper.BadRec #[(System.FilePath.mk (outDir ++ "/Tamper/BadRec.olean"), mdBadRec)]

  -- (d) Tampered inductive metadata (`MyNat` with `isRec := false`)
  let mut badIndConsts := privMd.constants
  for i in [:badIndConsts.size] do
    match badIndConsts[i]! with
    | .inductInfo v =>
      if v.name == `MyNat then
        badIndConsts := badIndConsts.set! i (.inductInfo { v with isRec := false })
    | _ => pure ()
  let mdBadInd := { privMd with constants := badIndConsts, isModule := false }
  saveModuleDataParts `Tamper.BadInd #[(System.FilePath.mk (outDir ++ "/Tamper/BadInd.olean"), mdBadInd)]

  -- (e) Mismatched exported vs private part: exported says `exp := 99`, private says `exp := 2`.
  let mut badExpConsts := expMd.constants
  for i in [:badExpConsts.size] do
    match badExpConsts[i]! with
    | .defnInfo v =>
      if v.name == `exp then
        badExpConsts := badExpConsts.set! i (.defnInfo { v with value := .lit (.natVal 99) })
    | _ => pure ()
  let expBad := { expMd with constants := badExpConsts }
  let mismatchBase := System.FilePath.mk (outDir ++ "/Tamper/PartMismatch.olean")
  saveModuleDataParts `Tamper.PartMismatch #[
    (mismatchBase, expBad),
    (OLeanLevel.server.adjustFileName mismatchBase, srvMd),
    (OLeanLevel.private.adjustFileName mismatchBase, privMd)
  ]

  -- (f) Ill-typed unsafe definition (accepted by both stock and leap)
  let badUnsafe : ConstantInfo := .defnInfo {
    name := `Tamper.illTypedUnsafe, levelParams := [], type := .const ``Nat [],
    value := .const ``True [], hints := .opaque, safety := .unsafe, all := [`Tamper.illTypedUnsafe]
  }
  let mdUnsafe := mkBase false #[{ module := `Init.Prelude, importAll := true }] #[badUnsafe]
  saveModuleDataParts `Tamper.IllTypedUnsafe #[(System.FilePath.mk (outDir ++ "/Tamper/IllTypedUnsafe.olean"), mdUnsafe)]

  -- (g) Tampered `Pkg.Base` (replaces `baseOk` proof with bogus `Nat`), written to a separate dir for import-tamper test.
  let mut badBasePriv := privMd.constants
  for i in [:badBasePriv.size] do
    match badBasePriv[i]! with
    | .thmInfo v =>
      if v.name == `baseOk then
        badBasePriv := badBasePriv.set! i (.thmInfo { v with value := .const ``Nat [] })
    | _ => pure ()
  let badBasePath := System.FilePath.mk (outDir ++ "/TamperBase/Pkg/Base.olean")
  IO.FS.createDirAll (System.FilePath.mk (outDir ++ "/TamperBase/Pkg"))
  saveModuleDataParts `Pkg.Base #[
    (badBasePath, expMd),
    (OLeanLevel.server.adjustFileName badBasePath, srvMd),
    (OLeanLevel.private.adjustFileName badBasePath, { privMd with constants := badBasePriv })
  ]

  -- (h) Tampered `Quot` entry in an `.olean` (`Quot` with wrong type `Prop`)
  let badQuot : ConstantInfo := .quotInfo {
    name := `Quot, levelParams := [`u], type := .sort .zero, kind := .type
  }
  let mdBadQuot := mkBase false #[{ module := `Init.Prelude, importAll := true }] #[badQuot]
  saveModuleDataParts `Tamper.BadQuot #[(System.FilePath.mk (outDir ++ "/Tamper/BadQuot.olean"), mdBadQuot)]

  -- (i) Target theorem colliding with an imported `opaque` of the same name and type (must be rejected like stock)
  let dupOpqThm : ConstantInfo := .thmInfo {
    name := `opqProp, levelParams := [], type := .const ``True [],
    value := .const ``True.intro [], all := [`opqProp]
  }
  let mdDupOpq := mkBase false #[{ module := `Pkg.Base, importAll := true }] #[dupOpqThm]
  saveModuleDataParts `Tamper.DupOpaqueThm #[(System.FilePath.mk (outDir ++ "/Tamper/DupOpaqueThm.olean"), mdDupOpq)]

  -- (j) Two-module forged import chain (`#1177` shape): `Tamper.ForgedA` claims `theorem boom : False := Prop`
  --     and `Tamper.ForgedB` imports `Tamper.ForgedA` with `theorem proofOfFalse : False := boom`.
  let forgedBoom : ConstantInfo := .thmInfo {
    name := `Tamper.boom, levelParams := [], type := .const ``False [],
    value := .sort .zero, all := [`Tamper.boom]
  }
  let mdForgedA := mkBase false #[{ module := `Init.Prelude, importAll := true }] #[forgedBoom]
  saveModuleDataParts `Tamper.ForgedA #[(System.FilePath.mk (outDir ++ "/Tamper/ForgedA.olean"), mdForgedA)]

  let forgedUse : ConstantInfo := .thmInfo {
    name := `Tamper.proofOfFalse, levelParams := [], type := .const ``False [],
    value := .const `Tamper.boom [], all := [`Tamper.proofOfFalse]
  }
  let mdForgedB := mkBase false #[{ module := `Tamper.ForgedA, importAll := true }] #[forgedUse]
  saveModuleDataParts `Tamper.ForgedB #[(System.FilePath.mk (outDir ++ "/Tamper/ForgedB.olean"), mdForgedB)]
EOF

LEAN_PATH="$LP" "$STOCK_BIN/lean" --run "$TAMPER/craft.lean" "$TAMPER/lib" "$PROJ/.lake/build/lib/lean/Pkg/Base.olean"
TLP="$TAMPER/lib:$LP"

check_both_reject() {
  local label="$1" mod="$2" expect_pat="$3"
  local s_rc=0 l_rc=0
  LEAN_PATH="$TLP" "$STOCK_LC" "$mod" >"$TMP/s.out" 2>"$TMP/s.err" || s_rc=$?
  HOME="$LEAP_HOME" LEAN_PATH="$TLP" "$LEAP_LC" "$mod" >"$TMP/l.out" 2>"$TMP/l.err" || l_rc=$?
  [ "$s_rc" -ne 0 ] || { echo "$label: stock unexpectedly succeeded"; return 1; }
  [ "$l_rc" -ne 0 ] || { echo "$label: leap unexpectedly succeeded"; return 1; }
  if [ -n "$expect_pat" ]; then
    grep -q "$expect_pat" "$TMP/l.err" || { echo "$label: leap stderr missing '$expect_pat':"; cat "$TMP/l.err"; return 1; }
  fi
  return 0
}

check "tamper-wrong-proof" check_both_reject "wrong-proof" Tamper.WrongProof "leanchecker found a problem in Tamper.WrongProof"
check "tamper-dup-opaque-thm" check_both_reject "dup-opaque-thm" Tamper.DupOpaqueThm "environment already contains"
check "tamper-bad-ctor-fields" check_both_reject "bad-ctor-fields" Tamper.BadCtor "constructor metadata mismatch"
check "tamper-bad-ctor-cidx" check_both_reject "bad-ctor-cidx" Tamper.BadCtorIdx "Invalid constructor MyNat.s"
check "tamper-bad-rec" check_both_reject "bad-rec" Tamper.BadRec "Invalid recursor MyNat.rec"

# Inductive metadata mismatch (stricter than stock).
check "tamper-bad-induct" bash -c '
  ! HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$TLP"'" "'"$LEAP_LC"'" Tamper.BadInd >"'"$TMP/bi.out"'" 2>"'"$TMP/bi.err"'" &&
  grep -q "Invalid inductive MyNat" "'"$TMP/bi.err"'"
'

# Tampered `Quot` entry in an `.olean` file (caught by quotient post-check).
check "tamper-bad-quot-olean" bash -c '
  ! HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$TLP"'" "'"$LEAP_LC"'" Tamper.BadQuot >"'"$TMP/bq.out"'" 2>"'"$TMP/bq.err"'" &&
  grep -q "Quotient constant mismatch on: Quot" "'"$TMP/bq.err"'"
'

# Exported/private part mismatch (stricter than stock).
check "tamper-part-mismatch" bash -c '
  ! HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$TLP"'" "'"$LEAP_LC"'" Tamper.PartMismatch >"'"$TMP/pm.out"'" 2>"'"$TMP/pm.err"'" &&
  grep -q "disagrees with private part" "'"$TMP/pm.err"'"
'

# Ill-typed unsafe definition (accepted by both).
check "ill-typed-unsafe-both-accept" bash -c '
  LEAN_PATH="'"$TLP"'" "'"$STOCK_LC"'" Tamper.IllTypedUnsafe >/dev/null 2>&1 &&
  HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$TLP"'" "'"$LEAP_LC"'" Tamper.IllTypedUnsafe >/dev/null 2>&1
'

# Tampered import theorem proof (`Pkg.Base.baseOk`): default mode trusts imported theorem proofs (matching stock),
# while `--fresh` checks every imported theorem proof and rejects on both stock and leap.
cp "$TAMPER/lib/TamperBase/Pkg/Base.olean"* "$PROJ/.lake/build/lib/lean/Pkg/"
check "tampered-import-thm-trusted-in-default-matches-stock" bash -c '
  (cd "'"$PROJ"'" && LEAN_PATH="'"$LP"'" "'"$STOCK_LC"'" Pkg.Use >/dev/null 2>&1) &&
  (cd "'"$PROJ"'" && HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$LP"'" "'"$LEAP_LC"'" Pkg.Use >/dev/null 2>&1)
'
check "tampered-import-thm-rejected-in-fresh" bash -c '
  ! (cd "'"$PROJ"'" && LEAN_PATH="'"$LP"'" "'"$STOCK_LC"'" --fresh Pkg.Use >/dev/null 2>&1) &&
  ! (cd "'"$PROJ"'" && HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$LP"'" "'"$LEAP_LC"'" --fresh Pkg.Use >"'"$TMP/ti.out"'" 2>"'"$TMP/ti.err"'")
'

# Two-module forged import chain (`#1177`): `Tamper.ForgedA` (`boom : False := Prop`) imported by `Tamper.ForgedB`.
# Plain `leanchecker Tamper.ForgedB` trusts imported theorem proofs (matching stock); `--fresh` rejects on both,
# and checking `Tamper.ForgedA` directly rejects in default mode on both.
check "forged-import-thm-default-matches-stock" bash -c '
  LEAN_PATH="'"$TLP"'" "'"$STOCK_LC"'" Tamper.ForgedB >/dev/null 2>&1 &&
  HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$TLP"'" "'"$LEAP_LC"'" Tamper.ForgedB >/dev/null 2>&1 &&
  ! HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$TLP"'" "'"$LEAP_LC"'" Tamper.ForgedA >"'"$TMP/fd.out"'" 2>"'"$TMP/fd.err"'" &&
  grep -q "value does not have the declared type" "'"$TMP/fd.err"'"
'
check "forged-import-thm-fresh" bash -c '
  ! LEAN_PATH="'"$TLP"'" "'"$STOCK_LC"'" --fresh Tamper.ForgedB >/dev/null 2>&1 &&
  ! HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$TLP"'" "'"$LEAP_LC"'" --fresh Tamper.ForgedB >"'"$TMP/ff.out"'" 2>"'"$TMP/ff.err"'" &&
  grep -q "value does not have the declared type" "'"$TMP/ff.err"'"
'

# 5. --from-export parity with stock (valid, bad proof, tampered Quot, malformed JSON).
EXP="$TMP/exports"
mkdir -p "$EXP"
cat > "$EXP/good.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"p"}}
{"in":3,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":2,"const":{"name":2,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}
{"thm":{"name":3,"levelParams":[],"type":1,"value":2,"all":[3]}}
EOF

cat > "$EXP/bad_proof.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":3,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"thm":{"name":3,"levelParams":[],"type":1,"value":1,"all":[3]}}
EOF

cat > "$EXP/malformed.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"bogus":123}
EOF

# Tampered `Quot` in --from-export: `Eq` is valid, `Quot` has a tampered type (`Prop`), so kernel accepts the
# canonical `Quot` declaration and the quotient post-check rejects the mismatch (matching stock stdout exactly).
cat > "$EXP/bad_quot.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"Eq"}}
{"in":2,"str":{"pre":1,"str":"refl"}}
{"in":3,"str":{"pre":1,"str":"rec"}}
{"in":4,"str":{"pre":0,"str":"u"}}
{"in":5,"str":{"pre":0,"str":"α"}}
{"in":6,"str":{"pre":0,"str":"a"}}
{"in":7,"str":{"pre":0,"str":"b"}}
{"in":8,"str":{"pre":0,"str":"motive"}}
{"in":9,"str":{"pre":0,"str":"h"}}
{"in":10,"str":{"pre":0,"str":"t"}}
{"in":11,"str":{"pre":0,"str":"v"}}
{"in":12,"str":{"pre":0,"str":"Quot"}}
{"il":1,"param":4}
{"il":2,"param":11}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"ie":2,"sort":2}
{"ie":3,"bvar":0}
{"ie":4,"bvar":1}
{"ie":5,"bvar":2}
{"ie":6,"bvar":3}
{"ie":7,"bvar":4}
{"ie":8,"forallE":{"name":7,"type":4,"body":0,"binderInfo":"default"}}
{"ie":9,"forallE":{"name":6,"type":3,"body":8,"binderInfo":"default"}}
{"ie":10,"forallE":{"name":5,"type":1,"body":9,"binderInfo":"implicit"}}
{"ie":11,"const":{"name":1,"us":[1]}}
{"ie":12,"app":{"fn":11,"arg":4}}
{"ie":13,"app":{"fn":12,"arg":3}}
{"ie":14,"app":{"fn":13,"arg":3}}
{"ie":15,"forallE":{"name":6,"type":3,"body":14,"binderInfo":"implicit"}}
{"ie":16,"forallE":{"name":5,"type":1,"body":15,"binderInfo":"implicit"}}
{"ie":17,"app":{"fn":11,"arg":5}}
{"ie":18,"app":{"fn":17,"arg":4}}
{"ie":19,"app":{"fn":18,"arg":3}}
{"ie":20,"forallE":{"name":0,"type":19,"body":2,"binderInfo":"default"}}
{"ie":21,"forallE":{"name":7,"type":4,"body":20,"binderInfo":"default"}}
{"ie":22,"app":{"fn":11,"arg":6}}
{"ie":23,"app":{"fn":22,"arg":5}}
{"ie":24,"app":{"fn":23,"arg":4}}
{"ie":25,"app":{"fn":5,"arg":3}}
{"ie":26,"app":{"fn":25,"arg":4}}
{"ie":27,"const":{"name":2,"us":[1]}}
{"ie":28,"app":{"fn":27,"arg":5}}
{"ie":29,"app":{"fn":28,"arg":4}}
{"ie":30,"app":{"fn":3,"arg":4}}
{"ie":31,"app":{"fn":30,"arg":29}}
{"ie":32,"app":{"fn":6,"arg":4}}
{"ie":33,"app":{"fn":32,"arg":3}}
{"ie":34,"forallE":{"name":10,"type":24,"body":33,"binderInfo":"default"}}
{"ie":35,"forallE":{"name":7,"type":6,"body":34,"binderInfo":"implicit"}}
{"ie":36,"forallE":{"name":9,"type":31,"body":35,"binderInfo":"default"}}
{"ie":37,"forallE":{"name":8,"type":21,"body":36,"binderInfo":"implicit"}}
{"ie":38,"forallE":{"name":6,"type":3,"body":37,"binderInfo":"implicit"}}
{"ie":39,"forallE":{"name":5,"type":1,"body":38,"binderInfo":"implicit"}}
{"ie":40,"lam":{"name":9,"type":31,"body":3,"binderInfo":"default"}}
{"ie":41,"lam":{"name":8,"type":21,"body":40,"binderInfo":"implicit"}}
{"ie":42,"lam":{"name":6,"type":3,"body":41,"binderInfo":"implicit"}}
{"ie":43,"lam":{"name":5,"type":1,"body":42,"binderInfo":"implicit"}}
{"inductive":{"types":[{"name":1,"levelParams":[4],"type":10,"numParams":2,"numIndices":1,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}],"ctors":[{"name":2,"levelParams":[4],"type":16,"induct":1,"cidx":0,"numParams":2,"numFields":0,"isUnsafe":false}],"recs":[{"name":3,"levelParams":[11,4],"type":39,"all":[1],"numParams":2,"numIndices":1,"numMotives":1,"numMinors":1,"rules":[{"ctor":2,"nfields":0,"rhs":43}],"k":true,"isUnsafe":false}]}}
{"quot":{"name":12,"levelParams":[4],"type":0,"kind":"type"}}
EOF

check "export-good-parity" bash -c '
  s=$("'"$STOCK_LC"'" --from-export "'"$EXP/good.ndjson"'" 2>/dev/null)
  l=$("'"$LEAP_LC"'" --from-export "'"$EXP/good.ndjson"'" 2>"'"$TMP/eg.err"'")
  [ "$s" = "$l" ] && grep -q "leanchecker: using leap'\''s kernel" "'"$TMP/eg.err"'"
'

check "export-silent-parity" bash -c '
  s=$("'"$STOCK_LC"'" --from-export --silent "'"$EXP/good.ndjson"'" 2>/dev/null)
  l=$("'"$LEAP_LC"'" --from-export --silent "'"$EXP/good.ndjson"'" 2>"'"$TMP/es.err"'")
  [ -z "$s" ] && [ -z "$l" ] && grep -q "leanchecker: using leap'\''s kernel" "'"$TMP/es.err"'"
'

check "export-bad-quot-parity" bash -c '
  s_rc=0; l_rc=0
  s=$("'"$STOCK_LC"'" --from-export "'"$EXP/bad_quot.ndjson"'" 2>/dev/null) || s_rc=$?
  l=$("'"$LEAP_LC"'" --from-export "'"$EXP/bad_quot.ndjson"'" 2>/dev/null) || l_rc=$?
  [ "$s_rc" -eq 1 ] && [ "$l_rc" -eq 1 ] && [ "$s" = "$l" ]
'

check "export-bad-proof-parity" bash -c '
  s_rc=0; l_rc=0
  s=$("'"$STOCK_LC"'" --from-export "'"$EXP/bad_proof.ndjson"'" 2>/dev/null) || s_rc=$?
  l=$("'"$LEAP_LC"'" --from-export "'"$EXP/bad_proof.ndjson"'" 2>/dev/null) || l_rc=$?
  [ "$s_rc" -eq 1 ] && [ "$l_rc" -eq 1 ] &&
  grep -q "Lean default kernel rejects the solution:" <<< "$s" &&
  grep -q "Lean default kernel rejects the solution:" <<< "$l"
'

check "export-malformed-parity" bash -c '
  ! "'"$STOCK_LC"'" --from-export "'"$EXP/malformed.ndjson"'" >/dev/null 2>&1 &&
  ! "'"$LEAP_LC"'" --from-export "'"$EXP/malformed.ndjson"'" >/dev/null 2>&1
'

printf '{"meta":{"formatVersion":"3.1.0"}}\n\n' > "$EXP/blank_line.ndjson"
check "export-blank-line-parity" bash -c '
  ! "'"$STOCK_LC"'" --from-export "'"$EXP/blank_line.ndjson"'" >/dev/null 2>&1 &&
  ! "'"$LEAP_LC"'" --from-export "'"$EXP/blank_line.ndjson"'" >/dev/null 2>&1
'

# 6. Release core all-or-nothing fallback when `LEAP_TOOLCHAIN` is provided.
if [ -n "${LEAP_TOOLCHAIN:-}" ] && [ -f "$LEAP_TOOLCHAIN/modules.txt" ]; then
  # Restore a clean untampered build of `Pkg.Base`/`Pkg.Use` (remove the tampered `.olean`s and `.trace`).
  rm -rf "$PROJ/.lake/build/lib/lean/Pkg"
  (cd "$PROJ" && "$STOCK_BIN/lake" build >"$TMP/lake2.log" 2>&1) || { cat "$TMP/lake2.log" >&2; exit 1; }

  # (a) No core `.olean` on LEAN_PATH and empty LEAN_SYSROOT: falls back to Leap's release core & reports it on stderr.
  mkdir -p "$TMP/empty-sysroot"
  check "release-core-fallback-when-no-core-olean" bash -c '
    HOME="'"$LEAP_HOME"'" LEAN_SYSROOT="'"$TMP/empty-sysroot"'" LEAN_PATH="'"$PROJ/.lake/build/lib/lean"'" \
      LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP_LC"'" Pkg.Use >"'"$TMP/rc1.out"'" 2>"'"$TMP/rc1.err"'" &&
    grep -q "loaded leap'\''s own core modules" "'"$TMP/rc1.err"'" &&
    HOME="'"$LEAP_HOME"'" LEAN_SYSROOT="'"$TMP/empty-sysroot"'" LEAN_PATH="'"$PROJ/.lake/build/lib/lean"'" \
      LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP_LC"'" --fresh Pkg.Use >"'"$TMP/rc1f.out"'" 2>"'"$TMP/rc1f.err"'" &&
    grep -q "checked leap'\''s own core modules from scratch" "'"$TMP/rc1f.err"'"
  '

  # (b) Partial core `.olean` on LEAN_PATH (only Init.Prelude): all-or-nothing refuses fallback and fails.
  mkdir -p "$TMP/partial-core/Init"
  cp "$STOCK_LIB/Init/Prelude.olean"* "$TMP/partial-core/Init/"
  check "release-core-all-or-nothing-refuses-mix" bash -c '
    ! HOME="'"$LEAP_HOME"'" LEAN_SYSROOT="'"$TMP/empty-sysroot"'" LEAN_PATH="'"$PROJ/.lake/build/lib/lean:$TMP/partial-core"'" \
      LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP_LC"'" Pkg.Use >"'"$TMP/rc2.out"'" 2>"'"$TMP/rc2.err"'"
  '
fi

# 7. Multi-target `module` project where several sibling leaves define the same top-level names (e.g. `main`, `main.match_1`).
MULTI="$TMP/multi_clash"
mkdir -p "$MULTI/Multi"
printf '%s\n' "$TOOLCHAIN" > "$MULTI/lean-toolchain"
cat > "$MULTI/lakefile.toml" << 'EOF'
name = "multi"
defaultTargets = ["Multi"]
[[lean_lib]]
name = "Multi"
EOF
cat > "$MULTI/Multi/Base.lean" << 'EOF'
module
@[expose] public def baseVal (n : Nat) : Nat := n + 1
EOF
cat > "$MULTI/Multi/ExeA.lean" << 'EOF'
module
public import Multi.Base
public def main (args : List String) : IO Unit :=
  match args with
  | [] => pure ()
  | _ :: _ => pure ()
EOF
cat > "$MULTI/Multi/ExeB.lean" << 'EOF'
module
public import Multi.Base
public def main (args : List String) : IO Unit :=
  match args with
  | [] => IO.println (baseVal 1)
  | x :: _ => IO.println x
EOF
cat > "$MULTI/Multi/ExeC.lean" << 'EOF'
module
public import Multi.Base
public def main (args : List String) : IO Unit :=
  match args with
  | [] => IO.println (baseVal 2)
  | _ => pure ()
EOF
cat > "$MULTI/Multi/Extra.lean" << 'EOF'
module
public import Multi.Base
public theorem extraOk : baseVal 3 = 4 := rfl
EOF
(cd "$MULTI" && "$STOCK_BIN/lake" build Multi.Base Multi.ExeA Multi.ExeB Multi.ExeC Multi.Extra >"$TMP/multi_lake.log" 2>&1) || { cat "$TMP/multi_lake.log" >&2; exit 1; }
MULTI_LP="$MULTI/.lake/build/lib/lean:$STOCK_LIB"
check "multi-target-module-sibling-clash" bash -c '
  LEAN_PATH="'"$MULTI_LP"'" "'"$STOCK_LC"'" Multi.Base Multi.ExeA Multi.ExeB Multi.ExeC Multi.Extra >"'"$TMP/mc_s.out"'" 2>"'"$TMP/mc_s.err"'" &&
  HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$MULTI_LP"'" "'"$LEAP_LC"'" Multi.Base Multi.ExeA Multi.ExeB Multi.ExeC Multi.Extra >"'"$TMP/mc_l.out"'" 2>"'"$TMP/mc_l.err"'"
'

# 7b. Non-leaf sibling clash with downstream consumers (`isolated_mods`, exact leaders),
# plus batched diamond restart (A+A' batched under one leader, B' clashes with A', D imports A and B'
# without A', exercising `RetryUnbatched` + `-v` deduplication) and direct own-clash restart.
DIAM="$TMP/diam_clash"
mkdir -p "$DIAM/Diam"
printf '%s\n' "$TOOLCHAIN" > "$DIAM/lean-toolchain"
cat > "$DIAM/lakefile.toml" << 'EOF'
name = "diam"
defaultTargets = ["Diam"]
[[lean_lib]]
name = "Diam"
EOF
cat > "$DIAM/Diam/A.lean" << 'EOF'
module
@[expose] public def aVal : Nat := 1
EOF
cat > "$DIAM/Diam/APrime.lean" << 'EOF'
module
@[expose] public def clashDef : Nat := 10
EOF
cat > "$DIAM/Diam/BPrime.lean" << 'EOF'
module
@[expose] public def clashDef : Nat := 20
EOF
cat > "$DIAM/Diam/UseAPrime.lean" << 'EOF'
module
public import Diam.APrime
public theorem useAPrimeOk : clashDef = 10 := rfl
EOF
cat > "$DIAM/Diam/UseBPrime.lean" << 'EOF'
module
public import Diam.BPrime
public theorem useBPrimeOk : clashDef = 20 := rfl
EOF
cat > "$DIAM/Diam/D.lean" << 'EOF'
module
public import Diam.A
public import Diam.BPrime
public theorem diamDOk : aVal + clashDef = 21 := rfl
EOF
cat > "$DIAM/Diam/OwnClash.lean" << 'EOF'
module
public import Diam.A
@[expose] public def clashDef : Nat := 30
public theorem ownClashOk : aVal + clashDef = 31 := rfl
EOF
cat > "$DIAM/Diam/MidBase.lean" << 'EOF'
module
public def midHidden : Nat := 7
EOF
cat > "$DIAM/Diam/Mid.lean" << 'EOF'
module
public import Diam.MidBase
import all Diam.MidBase
@[expose] public def midVal : Nat := 8
theorem midCheck : midHidden = 7 := rfl
EOF
cat > "$DIAM/Diam/TransClash.lean" << 'EOF'
module
public import Diam.Mid
@[expose] public def clashDef : Nat := 40
public theorem transClashOk : midVal + clashDef = 48 := rfl
EOF
(cd "$DIAM" && "$STOCK_BIN/lake" build Diam.A Diam.APrime Diam.BPrime Diam.UseAPrime Diam.UseBPrime Diam.D Diam.OwnClash Diam.MidBase Diam.Mid Diam.TransClash >"$TMP/diam_lake.log" 2>&1) || { cat "$TMP/diam_lake.log" >&2; exit 1; }
DIAM_LP="$DIAM/.lake/build/lib/lean:$STOCK_LIB"

check "multi-target-nonleaf-sibling-clash" bash -c '
  LEAN_PATH="'"$DIAM_LP"'" "'"$STOCK_LC"'" Diam.UseAPrime Diam.UseBPrime >"'"$TMP/nl_s.out"'" 2>"'"$TMP/nl_s.err"'" &&
  HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$DIAM_LP"'" "'"$LEAP_LC"'" Diam.UseAPrime Diam.UseBPrime >"'"$TMP/nl_l.out"'" 2>"'"$TMP/nl_l.err"'"
'

check "multi-target-diamond-sibling-clash" bash -c '
  LEAN_PATH="'"$DIAM_LP"'" "'"$STOCK_LC"'" -v Diam.UseAPrime Diam.D >"'"$TMP/dm_s.out"'" 2>"'"$TMP/dm_s.err"'" &&
  HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$DIAM_LP"'" "'"$LEAP_LC"'" -v Diam.UseAPrime Diam.D >"'"$TMP/dm_l.out"'" 2>"'"$TMP/dm_l.err"'" &&
  [ "$(grep -c "^replaying Diam\.D$" "'"$TMP/dm_l.out"'")" -eq 1 ] &&
  [ "$(grep -c "^replaying Diam\.UseAPrime$" "'"$TMP/dm_l.out"'")" -eq 1 ]
'

check "multi-target-own-clash" bash -c '
  LEAN_PATH="'"$DIAM_LP"'" "'"$STOCK_LC"'" Diam.UseAPrime Diam.OwnClash >"'"$TMP/oc_s.out"'" 2>"'"$TMP/oc_s.err"'" &&
  HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$DIAM_LP"'" "'"$LEAP_LC"'" Diam.UseAPrime Diam.OwnClash >"'"$TMP/oc_l.out"'" 2>"'"$TMP/oc_l.err"'"
'

# 7c. Transitive closure clash: Diam.APrime, Diam.Mid (import all Diam.MidBase), and Diam.TransClash.
check "multi-target-transitive-closure-clash" bash -c '
  LEAN_PATH="'"$DIAM_LP"'" "'"$STOCK_LC"'" Diam.UseAPrime Diam.TransClash >"'"$TMP/tc_s.out"'" 2>"'"$TMP/tc_s.err"'" &&
  HOME="'"$LEAP_HOME"'" LEAN_PATH="'"$DIAM_LP"'" "'"$LEAP_LC"'" Diam.UseAPrime Diam.TransClash >"'"$TMP/tc_l.out"'" 2>"'"$TMP/tc_l.err"'"
'

# 8. Freshly built `unsafe instance : Prop` (#1375) must be accepted, while a tampered `.oleap`
#    theorem record carrying bit 8 (`unsafe`) must be rejected by both default and `--fresh` `leanchecker`.
ln -sf "$LEAP_ELAB" "$TMP/bin/leap"
UTHM="$TMP/unsafe_thm_oleap"
mkdir -p "$UTHM"
printf '%s\n' "$TOOLCHAIN" > "$UTHM/lean-toolchain"
cat > "$UTHM/lakefile.toml" << 'EOF'
name = "unsafe_thm_oleap"
defaultTargets = ["UThm"]

[[lean_lib]]
name = "UThm"
EOF
cat > "$UTHM/UThm.lean" << 'EOF'
class P : Prop where
unsafe instance instSafe : P := ⟨⟩
theorem uThm : True := trivial
EOF
(cd "$UTHM" && HOME="$LEAP_HOME" LEAP_NATIVE=off "$TMP/bin/leap" build UThm >"$TMP/uthm_build.log" 2>&1) || { cat "$TMP/uthm_build.log" >&2; exit 1; }

check "unsafe-prop-instance-accepted" bash -c '
  (cd "'"$UTHM"'" && HOME="'"$LEAP_HOME"'" "'"$LEAP_LC"'" UThm >"'"$TMP/uprop_d.out"'" 2>"'"$TMP/uprop_d.err"'") &&
  (cd "'"$UTHM"'" && HOME="'"$LEAP_HOME"'" "'"$LEAP_LC"'" --fresh UThm >"'"$TMP/uprop_f.out"'" 2>"'"$TMP/uprop_f.err"'")
'
python3 - "$UTHM" << 'PY'
import json, struct, sys
from pathlib import Path
root = Path(sys.argv[1])
art_path = None
for d in (root / ".lake/leap").iterdir():
    st = d / "status.jsonl"
    if st.is_file():
        for line in st.read_text().splitlines():
            row = json.loads(line)
            if row.get("module") == "UThm":
                art_path = d / "artifacts" / f"{row['artifact']}.oleap"
                break
assert art_path and art_path.is_file(), f"missing UThm .oleap under {root}"
data = bytearray(art_path.read_bytes())
pos = data.find(b"leapcst\0")
assert pos >= 0, "leapcst magic not found in .oleap"
u32 = lambda off: struct.unpack_from("<I", data, pos + off)[0]
num_consts = u32(8 + 1 * 4)
off_const_offsets = u32(8 + 20 * 4)
off_const_records = u32(8 + 21 * 4)
flipped = 0
for i in range(num_consts):
    rec_off = off_const_records + u32(off_const_offsets + i * 4)
    n_lparams = u32(rec_off + 4)
    flags_off = pos + rec_off + 8 + (n_lparams + 1) * 4
    flags = struct.unpack_from("<I", data, flags_off)[0]
    if (flags & 0xff) == 2:  # Thm
        struct.pack_into("<I", data, flags_off, flags | (1 << 8))
        flipped += 1
assert flipped >= 1, "no theorem record found in UThm .oleap"
art_path.write_bytes(data)
PY

check "oleap-unsafe-theorem-rejected" bash -c '
  ! (cd "'"$UTHM"'" && HOME="'"$LEAP_HOME"'" "'"$LEAP_LC"'" UThm >"'"$TMP/uthm_d.out"'" 2>"'"$TMP/uthm_d.err"'") &&
  grep -q "unsafe flag" "'"$TMP/uthm_d.err"'" &&
  ! (cd "'"$UTHM"'" && HOME="'"$LEAP_HOME"'" "'"$LEAP_LC"'" --fresh UThm >"'"$TMP/uthm_f.out"'" 2>"'"$TMP/uthm_f.err"'") &&
  grep -q "unsafe flag" "'"$TMP/uthm_f.err"'"
'

# A module is held to its own imports, and a proof to come before what rests on it, also under `--fresh`, whose one environment has all the
# modules' constants: there a proof can rest on the same theorem of another module. The modules are made with stock Lean, which leaves out its check
# of them when it is told to. Stock's `--fresh` accepts most of them.
OWN="$TMP/own"
mkdir -p "$OWN/M"
cp "$PROJ/lean-toolchain" "$OWN/"
printf 'name = "own"\ndefaultTargets = ["M"]\n[[lean_lib]]\nname = "M"\nglobs = ["M.+"]\n' > "$OWN/lakefile.toml"
own() { printf "$2" > "$OWN/M/$1.lean"; }
# FILE IMPORT NAME=VALUE...: FILE proves each `NAME : P` by `VALUE`, in one mutual step, unchecked.
unchecked() {
  local file=$1 import=$2; shift 2
  { printf 'import M.%s\nimport Lean.Elab.Command\nopen Lean Meta\nset_option debug.skipKernelTC true\n' "$import"
    for thm in "$@"; do printf 'run_meta addDecl <| .thmDecl { name := `%s, levelParams := [], type := mkConst `P, value := mkConst `%s }\n' "${thm%=*}" "${thm#*=}"; done
  } > "$OWN/M/$file.lean"
}
own Base 'axiom P : Prop\naxiom h : P\naxiom h2 : P\n'
own A 'import M.Base\ntheorem OnlyInA : P := h\ntheorem T : P := h\n'
unchecked Self Base T=T
unchecked Loop Base L=T T=L
unchecked Sibling Base T=OnlyInA
unchecked Other Base U=OnlyInA
unchecked B Base L=T
unchecked C B T=L
unchecked B2 A L=T
# The proof uses a type whose constructor uses the theorem. The names are in either order, by which the checker takes them.
for names in "T U" "U T"; do
  set -- $names
  { printf 'import M.Base\nimport Lean.Elab.Command\nopen Lean Meta\nset_option debug.skipKernelTC true\ndef %s.first : Nat := 0\ndef %s.second : Nat := 0\n' "$1" "$2"
    printf 'run_meta addDecl <| .thmDecl { name := `T, levelParams := [], type := mkConst `P, value := mkLet `i (mkSort .zero) (mkConst `U) (mkConst `h) }\n'
    printf 'inductive U : Prop where\n  | mk (e : T = T)\n'; } > "$OWN/M/Type$1.lean"
done
own Second 'import M.Base\ntheorem one : P := h2\ntheorem T : P := one\ntheorem two : P := T\n'
own Hidden 'module\npublic import M.HiddenBase\ntheorem T : Q := q\npublic theorem viaHidden : Q := T\n'
own HiddenBase 'module\npublic axiom Q : Prop\npublic axiom q : Q\n'
own HiddenUser 'module\npublic import M.HiddenBase\nimport M.Hidden\ntheorem T : Q := viaHidden\npublic theorem user : Q := T\n'
for bad in Self Loop Sibling Other C TypeT TypeU; do
  own "${bad}After" "import M.A\nimport M.$bad\n"
  own "${bad}Before" "import M.$bad\nimport M.A\n"
done
own SecondAfter 'import M.A\nimport M.Second\n'
own SecondBefore 'import M.Second\nimport M.A\n'
(cd "$OWN" && "$STOCK_BIN/lake" build >"$TMP/own.log" 2>&1) || { cat "$TMP/own.log" >&2; exit 1; }
OWN_LP="$OWN/.lake/build/lib/lean:$STOCK_LIB"
own_fresh() { (cd "$OWN" && HOME="$LEAP_HOME" LEAN_PATH="$OWN_LP" "$LEAP_LC" --fresh "M.$1" >"$TMP/own.out" 2>&1); }
own_refused() { ! own_fresh "$1" && grep -q "while replaying declaration '$2'" "$TMP/own.out" && grep -q "unknown constant '$3'" "$TMP/own.out" || { cat "$TMP/own.out"; return 1; }; }
own_accepted() { own_fresh "$1" && (cd "$OWN" && LEAN_PATH="$OWN_LP" "$STOCK_LC" --fresh "M.$1" >"$TMP/own.stock" 2>&1) || { cat "$TMP/own.out" "$TMP/own.stock"; return 1; }; }
for at in After Before; do
  check "own-itself-$at" own_refused "Self$at" T T
  check "own-loop-$at" own_refused "Loop$at" "[LT]" "[LT]"
  check "own-second-proof-not-imported-$at" own_refused "Sibling$at" T OnlyInA
  check "own-not-imported-$at" own_refused "Other$at" U OnlyInA
  check "own-not-imported-below-$at" own_refused "C$at" L T
  for first in T U; do check "own-type-$first-$at" own_refused "Type$first$at" "[TU]" "[TU]"; done
  check "own-second-proof-$at" own_accepted "Second$at"
done
check "own-imported" own_accepted B2
check "own-hidden-theorem" own_accepted HiddenUser

echo "=== leanchecker-regress: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
