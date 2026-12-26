-- Well-founded definitions run `abstractNestedProofs` with `cache := false` (`WF/Main.lean`).
-- Repeated closures mentioning both an outer variable and their own binder under distinct outer
-- binders or match arms must share the same `_proof_N` auxiliary theorems as stock Lean.

private def wfUse (x y : Nat) (_h : x + y + 1 > 0) : Nat := x + y

private def wfWrap (f : Nat → Nat) : Nat := f 0

def wfRepeatedClosureBranches (n x : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 =>
    let a := wfWrap fun _w => wfWrap fun y => wfUse x y (Nat.succ_pos (x + y))
    let b := wfWrap fun _z => wfWrap fun y => wfUse x y (Nat.succ_pos (x + y))
    a + b + wfRepeatedClosureBranches n x
termination_by n

def wfRepeatedClosureArms (n x : Nat) (b : Bool) : Nat :=
  match n with
  | 0 => 0
  | n + 1 =>
    match b with
    | true =>
      wfWrap (fun y => wfUse x y (Nat.succ_pos (x + y))) + wfRepeatedClosureArms n x false
    | false =>
      wfWrap (fun y => wfUse x y (Nat.succ_pos (x + y))) + wfRepeatedClosureArms n x true
termination_by n
