import Lean.Meta.InferType

open Lean

@[noinline] private def nest (f : Expr) (n : Nat) : IO Expr := do
  let r ← IO.mkRef (mkBVar 0)
  for _ in [:n] do r.modify (mkApp f)
  r.get

-- Budget exhaustion while comparing children precedes a binder name or annotation mismatch.
run_meta do
  let nat := mkConst ``Nat
  let f := mkConst `f
  let a ← nest f 3
  let b ← nest f 3
  let x := mkBVar 0
  for (left, right) in [
      (mkLambda `x .default nat a, mkLambda `x .implicit nat b),
      (mkForall `x .default a x, mkForall `y .default b x),
      (mkLet `x nat a x, mkLet `y nat b x)] do
    guard ((← left.equalBudgeted right 3) == .undef)
    guard ((← left.equalBudgeted right 4) == .false)
    guard ((← left.eqvBudgeted right 4) == .true)

-- A shared application prefix costs one step per application, even at identical pointers.
-- A repeated argument pair shared between siblings is checked once.
run_meta do
  let f := mkConst `f
  let a ← nest f 3
  let b ← nest f 3
  let common := mkApp f (mkBVar 0)
  let x := mkApp common a
  let y := mkApp common b
  guard ((← x.equalBudgeted y 4) == .undef)
  guard ((← x.equalBudgeted y 5) == .true)
  let x := mkApp2 f a a
  let y := mkApp2 f b b
  guard ((← x.equalBudgeted y 4) == .undef)
  guard ((← x.equalBudgeted y 5) == .true)
  guard ((← a.equalBudgeted a 0) == .true)

-- A name mismatch after an exhausted comparison must evict the earlier entry.
run_meta do
  let nat := mkConst ``Nat
  let f := mkConst ``Nat.succ
  let a ← nest f 300
  let b ← nest f 300
  let ka ← Meta.mkExprConfigCacheKey (mkLambda `x .default nat a)
  let kb ← Meta.mkExprConfigCacheKey (mkLambda `y .default nat b)
  let cache : Meta.InferTypeCache := ({} : Meta.InferTypeCache).insert ka nat
  let ref ← IO.mkRef cache
  let miss ← cache.find? kb (fun updated => ref.set updated)
  guard miss.isNone
  let again ← (← ref.get).find? ka (fun _ => failure) 0
  guard again.isNone

-- The function spine pays for shared applications even if every argument
-- is identical. A repeated pair after an inline cache fills stays free.
run_meta do
  let f := mkConst `f
  let shared ← nest f 2
  let xs ← (Array.range 12).mapM fun _ => nest f 1
  let ys ← (Array.range 12).mapM fun _ => nest f 1
  let x := mkAppN f (xs ++ #[shared] ++ xs)
  let y := mkAppN f (ys ++ #[shared] ++ ys)
  guard ((← x.equalBudgeted y 36) == .undef)
  guard ((← x.equalBudgeted y 37) == .true)
  let spine := mkAppN f (Array.replicate 63 shared)
  let a ← nest f 0
  let b ← nest f 0
  let x := mkApp spine a
  let y := mkApp spine b
  guard ((← x.eqvBudgeted y 63) == .undef)
  guard ((← x.eqvBudgeted y 64) == .true)
