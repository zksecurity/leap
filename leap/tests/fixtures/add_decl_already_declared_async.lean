import Lean

open Lean Meta Elab Term Command

structure MyEquiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

instance : CoeFun (MyEquiv α β) (fun _ => α → β) where
  coe e := e.toFun

namespace ReentrantAddDecl

structure View (seq : Type) where
  leaderNum : Nat
  sessNum : seq
  deriving Ord

@[instance_reducible]
def lexOrdSigma [Ord α] [Ord β] : Ord ((_ : α) × β) where
  compare x y := lexOrd.compare (x.1, x.2) (y.1, y.2)

syntax (name := my_equiv) "my_equiv% " term : term

/-- Re-entrant term elaborator mirroring Veil's `veil_proxy_equiv%`: defines a proxy type and an
equivalence via `addAndCompile` while calling `synthesizeSyntheticMVarsNoPostponing`, which can
re-enter the same elaborator for a postponed sibling before the outer `addAndCompile` runs. -/
@[term_elab my_equiv]
def elabMyEquiv : TermElab := fun stx expectedType? =>
  match stx with
  | `(my_equiv% $t) => do
    let type ← Term.elabType t
    if let some expectedType := expectedType? then
      let equivType ← Term.elabType (← `(MyEquiv _ $(← Term.exprToSyntax type)))
      unless ← isDefEq expectedType equivType do
        throwError "mismatch"
    let type ← Term.tryPostponeIfHasMVars type "in my_equiv%"
    let type ← whnf type
    let .const declName _ := type.getAppFn | throwError "not const"
    let indVal ← getConstInfoInduct declName
    let proxyName := `Gen.Proxy ++ declName ++ `proxyType
    let equivName := `Gen.Proxy ++ declName ++ `equiv
    let levels := indVal.levelParams.map Level.param
    forallBoundedTelescope indVal.type indVal.numParams fun params _ => do
      let ctype := mkAppN (mkConst ``Sigma [Level.zero, Level.zero])
        #[mkConst ``Nat, mkLambda `x .default (mkConst ``Nat) params[0]!]
      let ctype' ← mkLambdaFVars params ctype
      if let some const := (← getEnv).find? proxyName then
        unless ← isDefEq const.value! ctype' do throwError "bad proxy"
      else
        addAndCompile <| Declaration.defnDecl {
          name := proxyName, levelParams := indVal.levelParams, safety := .safe,
          hints := .abbrev, type := ← inferType ctype', value := ctype'
        }
        setReducibleAttribute proxyName
        modifyEnv (addProtected · proxyName)
      let equivType ← mkAppM ``MyEquiv #[ctype, mkAppN (mkConst indVal.name levels) params]
      if let some const := (← getEnv).find? equivName then
        unless ← isDefEq const.type (← mkForallFVars params equivType) do throwError "bad equiv"
      else
        let equivBody ← `(term| {
          toFun := fun | ⟨a, b⟩ => View.mk a b,
          invFun := fun | View.mk a b => ⟨a, b⟩,
          right_inv := by intro x; cases x; rfl,
          left_inv := by intro x; cases x; rfl
        })
        let equiv ← Term.elabTerm equivBody equivType
        Term.synthesizeSyntheticMVarsNoPostponing
        let equiv' ← mkLambdaFVars params (← instantiateMVars equiv)
        addAndCompile <| Declaration.defnDecl {
          name := equivName, levelParams := indVal.levelParams, safety := .safe,
          hints := .abbrev, type := ← inferType equiv', value := equiv'
        }
        modifyEnv (addProtected · equivName)
    mkAppOptM equivName (type.getAppArgs.map some)
  | _ => throwUnsupportedSyntax

-- Case 1: Two occurrences in one theorem signature; the second triggers `synthesizeSyntheticMVarsNoPostponing`,
-- re-entering the first and declaring `equiv`, so the outer `addAndCompile` must throw `alreadyDeclared`
-- rather than staging a duplicate constant.
attribute [scoped instance] lexOrdSigma in
theorem View._proxyOrdHom (seq : Type) [Ord seq] :
    ∀ a1 a2, compare a1 a2 = compare ((my_equiv% View seq) a1) ((my_equiv% View seq) a2) := by
  intro a1 a2
  cases a1 with | mk x1 y1 =>
  cases a2 with | mk x2 y2 =>
  change compareLex (compareOn Prod.fst) (compareOn Prod.snd) (x1, y1) (x2, y2) =
    instOrdView.ord ⟨x1, y1⟩ ⟨x2, y2⟩
  unfold compareLex compareOn instOrdView.ord
  dsimp only
  simp [Ordering.then_eq]

-- Case 2: Direct duplicate staged `addDecl` under `Elab.async = true` (including with `sorry`, so no
-- spurious `declaration uses 'sorry'` warning is emitted) and `Elab.async = false`, plus `mutualDefnDecl`
-- colliding with an already-staged auxiliary declaration, plus backtracking past a staged declaration.
syntax (name := dup_staged) "dup_staged% " ident : term

@[term_elab dup_staged]
def elabDupStaged : TermElab := fun stx _ => do
  let `(dup_staged% $id) := stx | throwUnsupportedSyntax
  let n := `ReentrantAddDecl ++ id.getId
  let decl := Declaration.defnDecl {
    name := n, levelParams := [], safety := .safe, hints := .abbrev,
    type := mkConst ``Nat, value := mkNatLit 1
  }
  let declWithSorry := Declaration.defnDecl {
    name := n, levelParams := [], safety := .safe, hints := .abbrev,
    type := mkConst ``Nat,
    value := mkApp2 (mkConst ``sorryAx [Level.succ Level.zero]) (mkConst ``Nat) (mkConst ``false)
  }
  let saved ← saveState
  addAndCompile decl
  -- Backtracking hides the staged declaration, so re-adding it succeeds.
  saved.restore
  addAndCompile decl
  -- Adding the same name again on the same branch throws `(kernel) constant has already been declared`
  -- without logging a `sorry` warning.
  try
    addDecl declWithSorry
    throwError "expected alreadyDeclared for singleton"
  catch e =>
    logInfo m!"singleton: {← e.toMessageData.toString}"
  -- A mutual block naming an already-staged declaration also throws `alreadyDeclared`.
  let n2 := n ++ `other
  let mutDecl := Declaration.mutualDefnDecl [
    { name := n, levelParams := [], safety := .partial, hints := .opaque,
      type := mkConst ``Nat, value := mkNatLit 2 },
    { name := n2, levelParams := [], safety := .partial, hints := .opaque,
      type := mkConst ``Nat, value := mkNatLit 3 }
  ]
  try
    addDecl mutDecl
    throwError "expected alreadyDeclared for mutual"
  catch e =>
    logInfo m!"mutual: {← e.toMessageData.toString}"
  return mkConst n

/--
info: singleton: (kernel) constant has already been declared 'ReentrantAddDecl.stagedAsync'
---
info: mutual: (kernel) constant has already been declared 'ReentrantAddDecl.stagedAsync'
-/
#guard_msgs in
def checkAsyncDup : Nat := dup_staged% stagedAsync

/--
info: singleton: (kernel) constant has already been declared 'ReentrantAddDecl.stagedSync'
---
info: mutual: (kernel) constant has already been declared 'ReentrantAddDecl.stagedSync'
-/
#guard_msgs in
set_option Elab.async false in
def checkSyncDup : Nat := dup_staged% stagedSync

end ReentrantAddDecl
