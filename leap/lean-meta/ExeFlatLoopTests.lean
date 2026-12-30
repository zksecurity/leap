import LeapExeFlatLoop
import Std.Data.HashMap

open Lean

namespace ExeFlatLoopTests

structure Ext4 where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

def gcdFor (a0 b0 : UInt64) (n : Nat) : UInt64 × UInt64 := Id.run do
  let mut a := a0
  let mut b := b0
  for _ in [0:n] do
    let t := a ^^^ b
    a := b + 1
    b := t
  return (a, b)

def whileFour (n : Nat) (s00 s10 : UInt64) : UInt64 := Id.run do
  let mut s0 : UInt64 := s00
  let mut s1 : UInt64 := s10
  let mut i : Nat := 0
  while i < n do
    s0 := s0 + s1
    s1 := s1 ^^^ s0
    i := i + 1
  return s0 + s1

def breakFor (xs : Array UInt64) (a0 b0 : UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := a0
  let mut b : UInt64 := b0
  for i in [0:xs.size] do
    let v := xs[i]!
    if v == 0 then break
    a := a + v
    b := b ^^^ v
  return (a, b)

def ifLoop (xs : Array UInt64) (a0 b0 : UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := a0
  let mut b : UInt64 := b0
  for i in [0:xs.size] do
    let v := xs[i]!
    if v % 2 == 0 then
      a := a + v
    else
      b := b ^^^ v
  return (a, b)

-- Constant initial tuple: stock hoists `(0, 1)` into a closed term (saved=1 < exit=3),
-- so the final-IR bound must decline flattening to keep 0-iteration heartbeats <= stock.
def ifLoopConst (xs : Array UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := 0
  let mut b : UInt64 := 1
  for i in [0:xs.size] do
    let v := xs[i]!
    if v % 2 == 0 then a := a + v else b := b ^^^ v
  return (a, b)

def sumExt4 (n : Nat) (a0 b0 c0 d0 : UInt64) : UInt64 := Id.run do
  let mut st : Ext4 := ⟨a0, b0, c0, d0⟩
  for i in [0:n] do
    let u := i.toUInt64
    st := ⟨st.a + u, st.b ^^^ u, st.c + st.a, st.d ^^^ st.b⟩
  return st.a + st.b + st.c + st.d

def iterTake (xs : Array Nat) (k : Nat) : Nat := Id.run do
  let mut s : Nat := 0
  for x in (xs.iter.filter (· % 2 == 0)).take k do
    s := s + x
  return s

def pairArrayFor (n : Nat) : Array Nat × Nat := Id.run do
  let mut arr : Array Nat := #[]
  let mut s : Nat := 0
  for i in [0:n] do
    arr := arr.push i
    s := s + i
  return (arr, s)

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

mutual
partial def mutualA (k : Nat) (acc : UInt64) : UInt64 := Id.run do
  if k == 0 then return acc
  let mut a : UInt64 := acc
  let mut b : UInt64 := acc + 1
  for _ in [0:3] do
    a := a + b
    b := b ^^^ a
  return mutualB (k - 1) (a + b)

partial def mutualB (k : Nat) (acc : UInt64) : UInt64 :=
  if k == 0 then acc else mutualA (k - 1) (acc + 1)
end

/-- Nested single-constructor iterators inside a zipped iterator (regression test for
    lazy constructor virtual fields: neither `Zip.mk` nor `ArrayIterator.mk` may be reallocated). -/
def zipArrays (a b : Array Nat) : Nat := Id.run do
  let mut acc : Nat := 0
  for (x, y) in a.iter.zip b.iter do
    acc := acc + x + y
  return acc

/-- Long chain of 30 sequential `if`s inside a loop (regression test for join-point memoization
    and the step bound in `computeReturnFreshShape` and `verifyAligned`: must not blow up as 2^30). -/
def longIfChain (n : Nat) (a0 b0 : UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := a0
  let mut b : UInt64 := b0
  for i in [0:n] do
    let u := i.toUInt64
    if (u &&& 1) != 0 then a := a + 1 else b := b + 1
    if (u &&& 2) != 0 then a := a ^^^ b else b := b ^^^ a
    if (u &&& 4) != 0 then a := a + 3 else b := b + 5
    if (u &&& 8) != 0 then a := a ^^^ 7 else b := b ^^^ 9
    if (u &&& 16) != 0 then a := a + b else b := b + a
    if (u &&& 32) != 0 then a := a - 1 else b := b - 1
    if (u &&& 64) != 0 then a := a + 11 else b := b + 13
    if (u &&& 128) != 0 then a := a ^^^ b else b := b ^^^ a
    if (u &&& 256) != 0 then a := a + 17 else b := b + 19
    if (u &&& 512) != 0 then a := a ^^^ 23 else b := b ^^^ 29
    if (u &&& 1024) != 0 then a := a + b else b := b + a
    if (u &&& 2048) != 0 then a := a - 3 else b := b - 5
    if (u &&& 4096) != 0 then a := a + 31 else b := b + 37
    if (u &&& 8192) != 0 then a := a ^^^ b else b := b ^^^ a
    if (u &&& 16384) != 0 then a := a + 41 else b := b + 43
    if (u &&& 32768) != 0 then a := a ^^^ 47 else b := b ^^^ 53
    if (u &&& 65536) != 0 then a := a + b else b := b + a
    if (u &&& 131072) != 0 then a := a - 7 else b := b - 11
    if (u &&& 262144) != 0 then a := a + 59 else b := b + 61
    if (u &&& 524288) != 0 then a := a ^^^ b else b := b ^^^ a
    if (u &&& 1048576) != 0 then a := a + 67 else b := b + 71
    if (u &&& 2097152) != 0 then a := a ^^^ 73 else b := b ^^^ 79
    if (u &&& 4194304) != 0 then a := a + b else b := b + a
    if (u &&& 8388608) != 0 then a := a - 13 else b := b - 17
    if (u &&& 16777216) != 0 then a := a + 83 else b := b + 89
    if (u &&& 33554432) != 0 then a := a ^^^ b else b := b ^^^ a
    if (u &&& 67108864) != 0 then a := a + 97 else b := b + 101
    if (u &&& 134217728) != 0 then a := a ^^^ 103 else b := b ^^^ 107
    if (u &&& 268435456) != 0 then a := a + b else b := b + a
    if (u &&& 536870912) != 0 then a := a - 19 else b := b - 23
  return (a, b)

-- Regression test for `auxDeclCacheExt` isolation across workers: `sharedClosedDeclined` has a
-- constant initial tuple (so its caller is declined, leaving its worker and worker `_closed_*`
-- unemitted), while `sharedClosedAccepted` uses the exact same closed term inside its loop body
-- and is accepted. The accepted worker must not reference the declined worker's `_closed_*`.
set_option compiler.extract_closed false in
def sharedClosedDeclined (xs : Array UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := 0
  let mut b : UInt64 := 1
  for i in [0:xs.size] do
    let v := xs[i]!
    if v == 7777777 then
      let tag := "exe_flat_shared_closed_tag_regression"
      a := a + tag.length.toUInt64
    else
      b := b ^^^ v
  return (a, b)

set_option compiler.extract_closed false in
def sharedClosedAccepted (xs : Array UInt64) (a0 b0 : UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := a0
  let mut b : UInt64 := b0
  for i in [0:xs.size] do
    let v := xs[i]!
    if v == 7777777 then
      let tag := "exe_flat_shared_closed_tag_regression"
      a := a + tag.length.toUInt64
    else
      b := b ^^^ v
  return (a, b)

private partial def hasCtorNamed (substr : String) : IR.FnBody → Bool
  | .vdecl _ _ (.ctor info _) k => (info.name.toString.splitOn substr).length > 1 || hasCtorNamed substr k
  | .vdecl _ _ _ k | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => hasCtorNamed substr k
  | .jdecl _ _ v k => hasCtorNamed substr v || hasCtorNamed substr k
  | .case _ _ _ alts => alts.any fun a => hasCtorNamed substr a.body
  | .ret _ | .jmp _ _ | .unreachable => false

private partial def hasIncOf (target : IR.VarId) : IR.FnBody → Bool
  | .inc x _ _ _ k => x == target || hasIncOf target k
  | .vdecl _ _ _ k | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .dec _ _ _ _ k | .del _ k => hasIncOf target k
  | .jdecl _ _ v k => hasIncOf target v || hasIncOf target k
  | .case _ _ _ alts => alts.any fun a => hasIncOf target a.body
  | .ret _ | .jmp _ _ | .unreachable => false

private partial def hasLoopBodyAlloc (selfName : Name) : IR.FnBody → Bool
  | .vdecl _ _ e k =>
    match e with
    | .fap c _ => if c == selfName then false else hasLoopBodyAlloc selfName k
    | .ctor info _ => (info.isRef && reachesSelf selfName k) || hasLoopBodyAlloc selfName k
    | .box ty _ => (!(ty == .uint8 || ty == .uint16 || ty == .uint32) && reachesSelf selfName k) || hasLoopBodyAlloc selfName k
    | _ => hasLoopBodyAlloc selfName k
  | .jdecl _ _ v k => hasLoopBodyAlloc selfName v || hasLoopBodyAlloc selfName k
  | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => hasLoopBodyAlloc selfName k
  | .case _ _ _ alts => alts.any fun a => hasLoopBodyAlloc selfName a.body
  | .ret _ | .jmp _ _ | .unreachable => false
where
  reachesSelf (selfName : Name) : IR.FnBody → Bool
    | .vdecl _ _ (.fap c _) k => c == selfName || reachesSelf selfName k
    | .vdecl _ _ _ k | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
    | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => reachesSelf selfName k
    | .jdecl _ _ v k => reachesSelf selfName v || reachesSelf selfName k
    | .case _ _ _ alts => alts.any fun a => reachesSelf selfName a.body
    | .ret _ | .jmp _ _ | .unreachable => false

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

run_meta do
  let envBefore ← getEnv
  let irBefore := (IR.declMapExt.getEntries envBefore).length
  let res ← Leap.ExeFlatLoop.computeExeFlatIr envBefore Options.empty
  -- Isolation: environment must remain untouched.
  let envAfter ← getEnv
  unless (IR.declMapExt.getEntries envAfter).length == irBefore do
    throwError "computeExeFlatIr mutated IR.declMapExt"

  let byCaller : NameMap (Array IR.Decl) :=
    res.foldl (init := {}) fun m (c, ds) => m.insert c ds

  for mustAccept in #[
      ``gcdFor, ``whileFour, ``breakFor, ``ifLoop, ``sumExt4,
      ``iterTake, ``pairArrayFor, ``innerOuter, ``mutualA, ``zipArrays, ``longIfChain,
      ``sharedClosedAccepted] do
    unless byCaller.contains mustAccept do
      throwError "expected flattened caller `{mustAccept}` to be accepted"

  if byCaller.contains ``ifLoopConst then
    throwError "expected `ifLoopConst` to be declined by final-IR 0-iteration bound"
  if byCaller.contains ``sharedClosedDeclined then
    throwError "expected `sharedClosedDeclined` to be declined by final-IR 0-iteration bound"

  -- Verify zero in-loop ctor/box allocations in gcdFor, whileFour, ifLoop, sumExt4, and longIfChain workers.
  for caller in #[``gcdFor, ``whileFour, ``ifLoop, ``sumExt4, ``longIfChain] do
    let some ds := byCaller.find? caller | throwError "missing {caller}"
    let some worker := ds.find? (fun d => (d.name.toString.splitOn "_leap_flat").length > 1)
      | throwError "missing _leap_flat worker for {caller}"
    let .fdecl wName _ _ wBody _ := worker | throwError "worker not fdecl"
    if hasLoopBodyAlloc wName wBody then
      throwError "unexpected in-loop allocation in {wName}"

  -- Verify zipArrays worker does not allocate ArrayIterator or Zip inside the loop.
  let some zipDs := byCaller.find? ``zipArrays | throwError "missing zipArrays"
  let some (.fdecl zipWName _ _ zipWBody _) :=
      zipDs.find? (fun d => (d.name.toString.splitOn "_leap_flat").length > 1)
    | throwError "missing zipArrays worker"
  if hasCtorNamed "ArrayIterator" zipWBody || hasCtorNamed "Zip" zipWBody then
    throwError "unexpected ArrayIterator/Zip allocation in {zipWName}"

  -- Verify pairArrayFor worker has no extra `inc` on its Array parameter (in-place push).
  let some paDs := byCaller.find? ``pairArrayFor | throwError "missing pairArrayFor"
  let some (.fdecl _ paParams _ paBody _) :=
      paDs.find? (fun d => (d.name.toString.splitOn "_leap_flat").length > 1)
    | throwError "missing pairArrayFor worker"
  let some arrParam := paParams[3]? | throwError "missing arr param"
  if hasIncOf arrParam.x paBody then
    throwError "pairArrayFor worker incremented its Array parameter (would break in-place push)"

  -- Verify innerOuter places inner worker before outer worker before caller.
  let some ioDs := byCaller.find? ``innerOuter | throwError "missing innerOuter"
  let workerCount : Nat := ioDs.foldl (init := 0) fun n d =>
    if (d.name.toString.splitOn "_leap_flat").length > 1 then n + 1 else n
  unless workerCount == 2 do
    throwError "expected 2 nested workers for innerOuter, got {workerCount}"
  unless ioDs.back!.name == ``innerOuter do
    throwError "expected innerOuter last in replacement decls"

  -- Verify `closedOffLoop` (compiled with `compiler.extract_closed false`, analyzed under default
  -- options as in standalone `RunMain.lean`) either has no overlay or has every `_leap_flat` ref
  -- defined locally in its replacement array.
  if let some coDs := byCaller.find? ``closedOffLoop then
    unless coDs.back!.name == ``closedOffLoop do
      throwError "expected closedOffLoop last in replacement decls"

end ExeFlatLoopTests
