import Lean.Elab.BuiltinCommand
import Lean.Meta.Check
import Lean.Meta.Tactic.Simp.Main

open Lean Meta MonadRecDepth

namespace InferenceCache

axiom step : Nat → Nat
axiom poly.{u} (α : Type u) : α → α
axiom consume : (Nat → Nat) → Nat
axiom left : Nat → True
axiom right : Nat → True

private def key (e : Expr) := withInferTypeConfig (mkExprConfigCacheKey e)

private def cached (e : Expr) : MetaM Bool := do
  let cache := (← get).cache.inferType
  return (← cache.find? (← key e) (fun _ => pure ())).isSome

-- A cache miss needs another recursion frame for the head of an application.
private def atLimit (e : Expr) : MetaM Bool :=
  tryCatchRuntimeEx (do
    discard <| withRecDepth ((← getMaxRecDepth) - 1) <| inferType e
    pure true) fun ex =>
    if ex.isMaxRecDepth then pure false else throw ex

private def expectHit (e : Expr) (expected : Bool) : MetaM Unit := do
  let visible ← cached e
  let hit ← atLimit e
  unless visible == expected && hit == expected do
    throwError "expected {expected}, cache contains {visible}, inference succeeded {hit}"

run_meta do
  let step := mkConst ``step
  let x := mkApp step (mkNatLit 0)
  let y := mkApp step x
  resetCache
  let empty ← get
  discard <| inferType (mkMData {} x)
  let first ← get
  discard <| inferType y
  let both ← get
  set first
  expectHit x true
  expectHit y false
  set both
  expectHit y true
  withFreshCache do
    expectHit y false
    discard <| inferType y
    expectHit y true
  withTrackingZetaDelta do expectHit x false
  expectHit x true
  modifyEnv id
  expectHit x false
  set empty
  let saved ← Meta.saveState
  discard <| inferType y
  saved.restore
  expectHit y true
  expectHit x false
  resetCache
  expectHit y false
  withReader (fun (c : Meta.Context) => { c with cacheInferType := false }) do
    discard <| inferType x
  expectHit x false
  withConfig (fun c => { c with univApprox := false }) do
    discard <| inferType x
    expectHit x true
  expectHit x false
  withConfig (fun c => { c with
    beta := false
    iota := false
    zeta := false
    zetaDelta := false
    zetaHave := false
    proj := .no
    etaStruct := .none
    transparency := .reducible }) do
    discard <| inferType x
  expectHit x true
  withTransparency .all do expectHit x false
  let k ← key y
  modifyInferTypeCache fun c => c.insert k (mkConst ``Bool)
  guard (← inferType y <&> (·.isConstOf ``Bool))
  expectHit x true

run_meta do
  let nat := mkConst ``Nat
  let f := mkConst ``poly [0]
  let e := mkApp2 f nat (mkNatLit 0)
  discard <| inferType e
  guard (← cached f)
  resetCache
  discard <| inferType f
  guard (← cached f)
  let m ← mkFreshExprMVar nat
  let a := mkApp (mkConst ``step) m
  discard <| inferType a
  expectHit a false
  m.mvarId!.assign (mkNatLit 0)
  discard <| inferType a
  expectHit a false
  let t ← mkFreshExprMVar (mkSort 1)
  withLocalDeclD `g (← mkArrow nat t) fun g => do
    let app := mkApp g (mkNatLit 0)
    discard <| inferType app
    expectHit app false
  for n in [3, 65, 260] do
    let mut v := mkNatLit n
    for _ in [:n] do v := mkApp (mkConst ``step) v
    resetCache
    let p := mkApp (mkConst ``left) v
    guard (← isDefEq p (mkApp (mkConst ``right) v))
    expectHit p true
    let app := mkApp (mkConst ``step) (mkMData {} v)
    discard <| inferType (mkLambda `a .default nat app)
    expectHit app true

run_meta do
  let x := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
  let y := mkLambda `y .default (mkConst ``Nat) (mkBVar 0)
  guard (hash x == hash y)
  discard <| inferType x
  guard (← cached x)
  guard (!(← cached y))
  discard <| inferType y
  guard (← cached y)
  guard (!(← cached x))
  -- Equal hashes whose comparison exhausts the budget evict the stored key.
  let nest (a : Expr) := Id.run do
    let mut e := mkApp (mkConst ``consume) a
    for _ in [:70] do e := mkApp (mkConst ``step) e
    return e
  let a := nest x
  let b := nest y
  guard (hash a == hash b)
  discard <| inferType a
  expectHit a true
  expectHit b false
  expectHit a false

-- Equal but independently built expressions can exhaust the comparison
-- budget. A repeated lookup of the stored expression still succeeds.
@[noinline] private def chain (n seed : Nat) : Expr := Id.run do
  let mut e := mkNatLit seed
  for _ in [:n] do e := mkApp (mkConst ``step) e
  return e

run_meta do
  for n in [65, 123] do
    let a := chain n 13
    let b := chain n (n + 13 - n)
    resetCache
    discard <| inferType a
    discard <| inferType b
    expectHit b true
    expectHit a false
    resetCache
    discard <| inferType a
    expectHit a true
    expectHit b false

axiom combine : Nat → Nat → Nat

-- A nonempty zeta-delta set gives simp its own cache, including in Lean callbacks.
private def checkCallback (fresh fail : Bool) : MetaM Unit := do
  let app n := mkApp (mkConst ``step) (mkNatLit n)
  let x := app 17
  let y := app 18
  let e := mkApp2 (mkConst ``combine) (app 32) (mkNatLit 33)
  withLetDecl `localVal (mkConst ``Nat) (mkNatLit 44) fun z => do
    let ctx ← Simp.mkContext
    let ctx := if fresh then ctx.setZetaDeltaSet (({} : FVarIdSet).insert z.fvarId!) {} else ctx
    resetCache
    discard <| inferType x
    let visits ← IO.mkRef #[]
    let methods : Simp.Methods := { pre := fun a => do
      if a.isAppOf ``combine then
        let hit ← cached x
        let localHit ← cached y
        visits.modify (·.push (hit, localHit))
        discard <| inferType y
        if fail then throwError "expected interruption"
      return .continue }
    let threw ← try
      discard <| Simp.mainCore e ctx {} methods
      pure false
    catch _ => pure true
    let seen ← visits.get
    guard (threw == fail)
    guard (seen[0]? == some (!fresh, false))
    unless fail do guard (seen[1]? == some (!fresh, true))
    guard (← cached x)
    guard ((← cached y) == !fresh)

run_meta do
  for fresh in [false, true] do
    for fail in [false, true] do
      checkCallback fresh fail

axiom family : Nat → Type
axiom ofFunction : (Nat → Nat) → Type

-- A lambda and a let infer their body. Forall inference visits the
-- body first, then the domains from right to left.
private def checkBinders (n : Nat) : MetaM Unit := do
  let nat := mkConst ``Nat
  let a := chain n 13
  let b := chain n (n + 13 - n)
  let α := mkApp (mkConst ``family) a
  let β := mkApp (mkConst ``family) b
  let check (outer hit miss : Expr) : MetaM Unit := do
    resetCache
    discard <| inferType outer
    expectHit hit true
    expectHit miss false
  check (mkLambda `x .default α β) β α
  check (mkLet `x nat a b) b a
  check (mkForall `x .default α β) α β
  let mkDomain (name : Name) := mkApp (mkConst ``ofFunction) (mkLambda name .default nat a)
  let u := mkDomain `u
  let v := mkDomain `v
  let w := mkDomain `w
  check (mkForall `x .default u (mkForall `y .default v w)) u v
  expectHit w false

run_meta do
  for n in [65, 123] do checkBinders n

-- Register local instances before inferring the body, but check
-- universe arity while computing the level of each type.
run_meta do
  let check (dom body : Expr) (expected : String) : MetaM Unit := do
    let msg ← try
      discard <| inferType (mkForall `x .default dom body)
      pure "success"
    catch ex => ex.toMessageData.toString
    unless msg == expected do throwError "expected {expected}, got {msg}"
  check (mkConst `UnknownDomain) (mkConst `UnknownBody) "Unknown constant `UnknownDomain`"
  check (mkConst ``Nat [1]) (mkConst ``Bool [1]) "incorrect number of universe levels Bool"

end InferenceCache
