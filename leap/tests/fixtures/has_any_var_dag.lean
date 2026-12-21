import Lean

open Lean

def mkSharedDag (leaf : Expr) : Nat → Expr
  | 0 => leaf
  | n + 1 =>
    let sub := mkSharedDag leaf n
    mkApp sub sub

/-- info: (false, false) -/
#guard_msgs in
#eval do
  let fv := Expr.fvar ⟨`shared⟩
  let mv := Expr.mvar ⟨`shared⟩
  let r1 := (mkApp fv fv).hasAnyFVar fun id => dbgTrace s!"fvar {id.name}" fun _ => false
  let r2 := (mkApp mv mv).hasAnyMVar fun id => dbgTrace s!"mvar {id.name}" fun _ => false
  return (r1, r2)

/-- info: (true, true) -/
#guard_msgs in
#eval do
  let f1 := Expr.fvar ⟨`left⟩
  let f2 := Expr.fvar ⟨`right⟩
  let m1 := Expr.mvar ⟨`left⟩
  let m2 := Expr.mvar ⟨`right⟩
  let r1 := (mkApp f1 f2).hasAnyFVar fun id =>
    if id.name == `left then dbgTrace "left-fvar" fun _ => true
    else dbgTrace "right-fvar-UNREACHABLE" fun _ => false
  let r2 := (mkApp m1 m2).hasAnyMVar fun id =>
    if id.name == `left then dbgTrace "left-mvar" fun _ => true
    else dbgTrace "right-mvar-UNREACHABLE" fun _ => false
  return (r1, r2)

/-- info: (false, false) -/
#guard_msgs in
#eval do
  let a := Expr.fvar ⟨`a⟩
  let b := Expr.fvar ⟨`b⟩
  let t1 := mkApp a b
  let r1 := (mkApp t1 t1).hasAnyFVar fun id =>
    if id.name == `a then dbgTrace "A_LEFT_TRACE" fun _ => false else false
  let t2 := mkApp a b
  let r2 := (mkApp t2 t2).hasAnyFVar fun id =>
    if id.name == `b then dbgTrace "B_RIGHT_TRACE" fun _ => false else false
  return (r1, r2)

/-- info: (false, true, false, true) -/
#guard_msgs in
#eval do
  let fd := mkSharedDag (Expr.fvar ⟨`deep⟩) 35
  let md := mkSharedDag (Expr.mvar ⟨`deep⟩) 35
  let r1 := fd.hasAnyFVar fun id => id.name == `other
  let r2 := fd.hasAnyFVar fun id => id.name == `deep
  let r3 := md.hasAnyMVar fun id => id.name == `other
  let r4 := md.hasAnyMVar fun id => id.name == `deep
  return (r1, r2, r3, r4)

/-- info: (true, 3) -/
#guard_msgs in
#eval do
  let ref ← IO.mkRef (0 : Nat)
  let fv := Expr.fvar ⟨`cnt⟩
  let t := mkApp (mkApp fv fv) (mkApp fv fv)
  let res := unsafe t.hasAnyFVar fun _ =>
    unsafeBaseIO do
      ref.modify (· + 1)
      return (← ref.get) >= 3
  return (res, ← ref.get)
