module
public import Lean
meta import Lean
/-! A lens whose first part is a `match`, on which the type of the second depends. The exported view doesn't have the matcher: to reduce the
type fails there, and the compiler takes the type that the module itself has. -/
public section
universe u v w
@[expose, reducible] def Alg (α : Type u) := α → Type w
structure Poly where
  A : Type u
  B : A → Type v
inductive Tree (P : Poly.{u, v}) (α : Type w) where
  | pure : α → Tree P α
  | node (a : P.A) (rest : P.B a → Tree P α) : Tree P α
@[expose] def Tree.Path {P : Poly.{u, v}} {α : Type w} : Tree P α → Type v
  | .pure _ => PUnit
  | .node a rest => (b : P.B a) × Path (rest b)
@[expose, reducible] def base : Poly.{u + 1, u} := ⟨Type u, fun X => X⟩
structure Lens (P Q : Poly.{u, v}) where
  toA : P.A → Q.A
  toB : (a : P.A) → Q.B (toA a) → P.B a
@[expose, reducible] def paths (γ : Type (u + 1)) : Poly.{u + 1, u} := ⟨(_ : Tree base.{u} PUnit.{u + 1}) × γ, fun p => p.1.Path⟩
@[expose, reducible] def prod (P Q : Poly.{u, v}) : Poly.{u, v} := ⟨P.A × Q.A, fun p => P.B p.1 ⊕ Q.B p.2⟩
/-- A lens whose first part is a `match`, on which the type of the second depends. -/
def interleave (γ : Type (u + 1)) (c : γ) : Lens (prod (paths γ) (paths γ)) (paths γ) where
  toA := fun (a₁, a₂) =>
    ⟨.node (ULift.{u} Bool) fun
        | ⟨true⟩ => a₁.1
        | ⟨false⟩ => a₂.1, c⟩
  toB := fun (_, _) => fun
    | ⟨⟨true⟩, tr⟩ => .inl tr
    | ⟨⟨false⟩, tr⟩ => .inr tr
end
open Lean Meta in
run_meta do
  let info ← withoutExporting <| getConstInfo ``interleave
  lambdaTelescope info.value! fun _ b => do
    forallBoundedTelescope (← inferType b.appArg!) (some 2) fun xs _ => do
      let type ← inferType xs[1]!
      let shown (view : String) (x : MetaM Expr) : MetaM Unit := do
        try logInfo m!"{view}: {← x}" catch e => logInfo m!"{view} fails: {e.toMessageData}"
      for (name, reduce) in [("whnf", whnf), ("whnfCore", (whnfCore ·)), ("whnfR", whnfR), ("whnfI", whnfI)] do
        shown s!"{name}, own" (withoutExporting <| reduce type)
        shown s!"{name}, exported" (withExporting <| reduce type)
      shown "isDefEq, exported" (withExporting do return toExpr (← isDefEq type (mkConst ``Nat)))
      shown "reduceMatcher?, exported" (withExporting do
        let some m := type.find? (·.getAppFn.constName?.any fun n => (toString n).endsWith "match_3") | throwError "no match"
        match ← reduceMatcher? m with
        | .reduced e => return e
        | .stuck e => return mkApp (mkConst `stuck) e
        | .notMatcher => return mkConst `notMatcher
        | .partialApp => return mkConst `partialApp)
      shown "of the first argument alone, exported" (withExporting do
        let some m := type.find? (·.getAppFn.constName?.any fun n => (toString n).endsWith "match_3") | throwError "no match"
        match ← reduceMatcher? (mkApp m.getAppFn m.getAppArgs[0]!) with
        | .partialApp => return mkConst `partialApp
        | _ => return mkConst `other)
