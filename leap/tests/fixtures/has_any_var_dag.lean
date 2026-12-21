import Lean

open Lean

def mkSharedDag (leaf : Expr) : Nat → Expr
  | 0 => leaf
  | n + 1 =>
    let sub := mkSharedDag leaf n
    mkApp sub sub

@[noinline] def interpSharedFVarTrace (e : Expr) : Bool :=
  e.hasAnyFVar fun id => dbgTrace s!"fvar {id.name}" fun _ => false

@[noinline] def interpSharedMVarTrace (e : Expr) : Bool :=
  e.hasAnyMVar fun id => dbgTrace s!"mvar {id.name}" fun _ => false

@[noinline] def interpShortCircuitFVar (e : Expr) : Bool :=
  e.hasAnyFVar fun id =>
    if id.name == `left then dbgTrace "left-fvar" fun _ => true
    else dbgTrace "right-fvar-UNREACHABLE" fun _ => false

@[noinline] def interpShortCircuitMVar (e : Expr) : Bool :=
  e.hasAnyMVar fun id =>
    if id.name == `left then dbgTrace "left-mvar" fun _ => true
    else dbgTrace "right-mvar-UNREACHABLE" fun _ => false

@[noinline] def interpCompoundLeftTrace (e : Expr) : Bool :=
  e.hasAnyFVar fun id =>
    if id.name == `a then dbgTrace "A_LEFT_TRACE" fun _ => false else false

@[noinline] def interpCompoundRightTrace (e : Expr) : Bool :=
  e.hasAnyFVar fun id =>
    if id.name == `b then dbgTrace "B_RIGHT_TRACE" fun _ => false else false

@[noinline] def interpPureFVarEq (target : Name) (e : Expr) : Bool :=
  e.hasAnyFVar fun id => id.name == target

@[noinline] def interpPureMVarEq (target : Name) (e : Expr) : Bool :=
  e.hasAnyMVar fun id => id.name == target

@[noinline] unsafe def interpUnsafeCounter (e : Expr) : IO (Bool × Nat) := do
  let ref ← IO.mkRef (0 : Nat)
  let res := e.hasAnyFVar fun _ =>
    unsafeBaseIO do
      ref.modify (· + 1)
      return (← ref.get) >= 3
  return (res, ← ref.get)

/--
info: fvar shared
fvar shared
mvar shared
mvar shared
---
info: (false, false)
-/
#guard_msgs in
#eval do
  let fv := Expr.fvar ⟨`shared⟩
  let mv := Expr.mvar ⟨`shared⟩
  return (interpSharedFVarTrace (mkApp fv fv), interpSharedMVarTrace (mkApp mv mv))

/--
info: left-fvar
left-mvar
---
info: (true, true)
-/
#guard_msgs in
#eval do
  let f1 := Expr.fvar ⟨`left⟩
  let f2 := Expr.fvar ⟨`right⟩
  let m1 := Expr.mvar ⟨`left⟩
  let m2 := Expr.mvar ⟨`right⟩
  return (interpShortCircuitFVar (mkApp f1 f2), interpShortCircuitMVar (mkApp m1 m2))

/--
info: A_LEFT_TRACE
A_LEFT_TRACE
B_RIGHT_TRACE
B_RIGHT_TRACE
---
info: (false, false)
-/
#guard_msgs in
#eval do
  let a := Expr.fvar ⟨`a⟩
  let b := Expr.fvar ⟨`b⟩
  let t1 := mkApp a b
  let t2 := mkApp a b
  return (interpCompoundLeftTrace (mkApp t1 t1), interpCompoundRightTrace (mkApp t2 t2))

/-- info: (true, 3) -/
#guard_msgs in
#eval do
  let fv := Expr.fvar ⟨`cnt⟩
  let t := mkApp (mkApp fv fv) (mkApp fv fv)
  unsafe interpUnsafeCounter t
