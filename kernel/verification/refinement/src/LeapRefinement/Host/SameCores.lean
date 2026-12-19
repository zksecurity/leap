module

public import LeapRefinement.Host.SameHistoriesCongr
public import LeapRefinement.Host.Twin.Ops
public meta import Lean
public meta import LeapRefinement.Host.DeriveBodies

/-!
# The twin's cores against the fine host's

`derive_same_histories M` declares, for each twin core `Leap.Host.Twin.Body.c` the module `M` declares, the comparison
`Leap.Host.Same.c : ∀ args, Body.SameHistories (g args) ((Leap.Host.Twin.Body.c args).expand Twin.fineOp)` with `g` the
`Generated` core of the same source instance. The proof follows the two cores' shared shape: binds, lifts, conditions
and cases pair up (`Body.Same`, `MBody.Same`); a twin read of a cut key meets the key's `Generated` body, which
`Twin.fineOp` names; a call meets the callee's comparison, declared before it; a mutual block's members pair up as local
bodies of their group.
-/

public meta section

open Lean Meta Elab Command Leap.Host.Occurrence

namespace Leap.Host.SameCores

/-- The comparison of a twin core. -/
def sameName (core : Name) : Name :=
  `Leap.Host.Same ++ core.replacePrefix `Leap.Host.Twin.Body .anonymous

def isTwinCore (n : Name) : Bool := (`Leap.Host.Twin.Body).isPrefixOf n
def isGenCore (n : Name) : Bool := (`Leap.Host.Generated.Body).isPrefixOf n

/-- The combinators the comparison pairs; anything else at the head of a side is unfolded. -/
def shapes : List Name :=
  [``Body.bind, ``Body.lift, ``Body.read, ``Body.mutual, ``dite, ``MBody.bind, ``MBody.ofBody, ``MBody.call]

def isShape (e : Expr) : MetaM Bool := do
  let some c := e.getAppFn.constName? | return true
  let env ← getEnv
  return shapes.contains c || isCasesOnRecursor env c || (env.find? c matches some (.recInfo _)) || isTwinCore c ||
    isGenCore c

/-- A side with its head unfolded to one of the paired shapes; cores stay named. -/
def norm (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta
  if ← isShape e then return e
  whnfHeadPred e fun e => return !(← isShape e)

/-- The structures a lifted computation splits into against a body of the same shape. -/
def liftedShapes : List Name := [``Aeneas.Std.bind, ``Bind.bind, ``dite, ``ite]

/-- A lifted computation unfolded to a bind, a condition or a match. -/
def normLifted (e : Expr) : MetaM Expr := do
  whnfHeadPred (← instantiateMVars e) fun e => do
    let some c := e.getAppFn.constName? | return false
    let env ← getEnv
    return !(liftedShapes.contains c || isCasesOnRecursor env c || (env.find? c matches some (.recInfo _)))

/-- One layer of a core's definition, normalized. -/
def unfoldCore (e : Expr) : MetaM (Option Expr) := do
  let some e' ← unfoldDefinition? e | return none
  return some (← norm e')

/-- The goal with its two sides replaced by definitionally equal ones; `pos` is the position of the twin side among
the expansion's arguments. -/
def setSides (g : MVarId) (G T : Expr) (pos : Nat) : MetaM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  let E := ty.appArg!
  let args := ty.getAppArgs
  if args[args.size - 2]! == G && E.getArg! pos == T then return g
  let E' := mkAppN E.getAppFn (E.getAppArgs.set! pos T)
  g.change (mkAppN ty.getAppFn ((args.set! (args.size - 2) G).set! (args.size - 1) E')) (checkDefEq := false)

def applyConst (g : MVarId) (c : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels c)

/-- The major premise of a `casesOn` or recursor application. -/
def casesMajor? (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  let env ← getEnv
  if let some (.recInfo r) := env.find? c then return e.getArg? r.getMajorIdx
  unless isCasesOnRecursor env c do return none
  let .inductInfo ind ← getConstInfo c.getPrefix | return none
  return e.getArg? (ind.numParams + 1 + ind.numIndices)

mutual

/-- A goal of the comparison, after its binders. -/
partial def prove (g : MVarId) : MetaM Unit := do
  let (_, g) ← g.intros
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOf ``Body.SameHistories then proveBody g
  else if ty.isAppOf ``MBody.Equiv then proveMember g
  else throwError "not a comparison: {ty}"

/-- Split on the discriminant both sides match on. -/
partial def proveCases (g : MVarId) (d : Expr) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let isBody := ty.isAppOf ``Body.SameHistories
  let isMBody := ty.isAppOf ``MBody.Equiv
  if isBody || isMBody then
    let pos := if isBody then 3 else 5
    let tyArgs := ty.getAppArgs
    let G := tyArgs[tyArgs.size - 2]!
    let E := tyArgs[tyArgs.size - 1]!
    let T := E.getArg! pos
    let tHead := T.getAppFn
    let tArgs := T.getAppArgs
    if let .const c usC := tHead then
      let env ← getEnv
      if isCasesOnRecursor env c then
        let .inductInfo ind ← getConstInfo c.getPrefix | unreachable!
        let majorIdx := ind.numParams + 1
        if ind.numIndices == 0 && tArgs.size == majorIdx + 1 + ind.ctors.length then
          let us := if usC.length > ind.levelParams.length then usC.tail! else usC
          let params := tArgs.extract 0 ind.numParams
          let dType := mkAppN (mkConst ind.name us) params
          let tAlts := tArgs.extract (majorIdx + 1) tArgs.size
          let sameCase (X : Expr) : Option (Expr × Array Expr) :=
            if X.getAppFn.isConstOf c && X.getAppNumArgs == tArgs.size && X.getArg! majorIdx == d then
              some (X.getAppFn, X.getAppArgs)
            else none
          let gMatch? ← do
            if let some (gHead, gArgs) := sameCase G then
              pure (some (false, gHead, gArgs))
            else if isBody && G.isAppOfArity ``Body.lift 3 then
              let inner := G.getArg! 2
              if let some (gHead, gArgs) := sameCase inner then
                pure (some (true, gHead, gArgs))
              else if let .const mc mus := inner.getAppFn then
                if ← isMatcher mc then
                  let unfolded := (mkAppN (← instantiateValueLevelParams (← getConstInfo mc) mus) inner.getAppArgs).headBeta
                  pure ((sameCase unfolded).map fun (gHead, gArgs) => (true, gHead, gArgs))
                else pure none
              else pure none
            else pure none
          if let some (lifted, gHead, gArgs) := gMatch? then
            let gAlts := gArgs.extract (majorIdx + 1) gArgs.size
            let mkG (x : Expr) :=
              let core := mkAppN gHead (gArgs.set! majorIdx x)
              if lifted then mkApp G.appFn! core else core
            let mkT (x : Expr) := mkAppN tHead (tArgs.set! majorIdx x)
            let mkE (t' : Expr) := mkAppN E.getAppFn (E.getAppArgs.set! pos t')
            let mkGoal (g' t' : Expr) :=
              mkAppN ty.getAppFn ((tyArgs.set! (tyArgs.size - 2) g').set! (tyArgs.size - 1) (mkE t'))
            let motive := mkLambda `x .default dType (mkGoal (mkG (.bvar 0)) (mkT (.bvar 0)))
            let mut subProofs := #[]
            for i in [0:ind.ctors.length] do
              let ctor := ind.ctors[i]!
              let ctorTy := (← getConstInfo ctor).instantiateTypeLevelParams us
              let subProof ← forallTelescope (← instantiateForall ctorTy params) fun fields _ => do
                let gBranch :=
                  let b := (mkAppN gAlts[i]! fields).headBeta
                  if lifted then mkApp G.appFn! b else b
                let tBranch := (mkAppN tAlts[i]! fields).headBeta
                let m ← mkFreshExprSyntheticOpaqueMVar (mkGoal gBranch tBranch)
                prove m.mvarId!
                mkLambdaFVars fields (← instantiateMVars m)
              subProofs := subProofs.push subProof
            let levels := if (← getConstInfo c).levelParams.length > us.length then Level.zero :: us else us
            g.assign (mkAppN (mkConst c levels) (params ++ #[motive, d] ++ subProofs))
            return
  let (fv, g) ← if d.isFVar then pure (d.fvarId!, g) else do
    let (fvs, g) ← g.generalize #[{ expr := d }]
    pure (fvs[0]!, g)
  for sub in ← g.cases fv do prove sub.mvarId

/-- `Body.SameHistories G (T.expand op)`. -/
partial def proveBody (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let G ← norm ty.appFn!.appArg!
  let E0 := ty.appArg!
  let E ← if E0.isAppOf ``Body.expand then pure E0
    else whnfHeadPred E0 fun e => return !e.isAppOf ``Body.expand
  let g ← if E == E0 then pure g else g.change (mkApp ty.appFn! E) (checkDefEq := false)
  let T ← norm (E.getArg! 3)
  let σ := E.getArg! 0
  let τ := E.getArg! 1
  let α := E.getArg! 2
  let op := E.getArg! 4
  let g ← setSides g G T 3
  let some c := T.getAppFn.constName? | throwError "no comparison for {T}"
  if isTwinCore c then
    if (← getEnv).contains (sameName c) then
      let sInfo ← getConstInfo (sameName c)
      let rec stripForalls : Expr → Expr
        | .forallE _ _ b _ => stripForalls b
        | e => e
      let sRet := stripForalls sInfo.type
      let gPat := sRet.appFn!.appArg!
      if sRet.isAppOf ``Body.SameHistories && G.getAppFn == gPat.getAppFn && G.getAppArgs == T.getAppArgs then
        g.assign (mkAppN (mkConst (sameName c)) T.getAppArgs)
        return
      let applied ← observing? do
        let gs ← applyConst g (sameName c)
        unless gs.isEmpty do throwError "{sameName c} leaves goals against {G}"
      if applied.isSome then return
    let some T' ← unfoldCore T | throwError "cannot unfold {T}"
    let G' ← if G.getAppFn.constName?.any isGenCore then pure ((← unfoldCore G).getD G) else pure G
    return ← proveBody (← setSides g G' T' 3)
  if G.getAppFn.constName?.any isGenCore then
    if let some G' ← unfoldCore G then return ← proveBody (← setSides g G' T 3)
  -- A lifted computation against a body that splits it: the computation's own bind or condition; a match splits
  -- below on the discriminant both sides share.
  let (g, G) ← if G.isAppOf ``Body.lift && c != ``Body.lift && c != ``Body.read then do
      let G' := mkApp G.appFn! (← normLifted G.appArg!)
      pure (← setSides g G' T 3, G')
    else pure (g, G)
  let genSig := mkConst ``Leap.Host.Generated.signature
  if G.isAppOf ``Body.lift && c != ``Body.lift && c != ``Body.read then
    let e := G.appArg!
    if c == ``Body.bind && ((e.isAppOfArity ``Aeneas.Std.bind 4) || (e.isAppOfArity ``Bind.bind 6)) then
      let (a1, a2, e1, e2) := if e.getAppNumArgs == 4
        then (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3)
        else (e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5)
      let lifted := mkAppN (mkConst ``Body.bind) #[genSig, a1, a2,
        mkAppN (mkConst ``Body.lift) #[genSig, a1, e1],
        mkLambda `x .default a1 (mkAppN (mkConst ``Body.lift) #[genSig, a2, mkApp e2 (.bvar 0)])]
      let sub ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Body.SameHistories) #[a2, lifted, mkAppN (mkConst ``Body.expand) #[σ, τ, a2, T, op]])
      g.assign (mkAppN (mkConst ``Body.Same.lift_bind) #[a1, a2, σ, op, e1, e2, T, sub])
      proveBody sub.mvarId!
      return
    if c == ``Body.bind && (e.isAppOf ``Aeneas.Std.bind || e.isAppOf ``Bind.bind) then
      for sub in ← applyConst g ``Body.Same.lift_bind do prove sub
      return
    if c == ``dite && e.isAppOfArity ``dite 5 then
      let cond := e.getArg! 1; let dec := e.getArg! 2; let a := e.getArg! 3; let b := e.getArg! 4
      let lifted := mkAppN (mkConst ``dite [Level.one]) #[mkApp2 (mkConst ``Body) genSig α, cond, dec,
        mkLambda `h .default cond (mkAppN (mkConst ``Body.lift) #[genSig, α, mkApp a (.bvar 0)]),
        mkLambda `h .default (mkNot cond) (mkAppN (mkConst ``Body.lift) #[genSig, α, mkApp b (.bvar 0)])]
      let sub ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Body.SameHistories) #[α, lifted, mkAppN (mkConst ``Body.expand) #[σ, τ, α, T, op]])
      g.assign (mkAppN (mkConst ``Body.Same.lift_dite) #[α, σ, op, cond, dec, a, b, T, sub])
      proveBody sub.mvarId!
      return
    if c == ``dite && e.isAppOfArity ``ite 5 then
      let cond := e.getArg! 1; let dec := e.getArg! 2; let a := e.getArg! 3; let b := e.getArg! 4
      let lifted := mkAppN (mkConst ``dite [Level.one]) #[mkApp2 (mkConst ``Body) genSig α, cond, dec,
        mkLambda `x .default cond (mkAppN (mkConst ``Body.lift) #[genSig, α, a]),
        mkLambda `x .default (mkNot cond) (mkAppN (mkConst ``Body.lift) #[genSig, α, b])]
      let sub ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Body.SameHistories) #[α, lifted, mkAppN (mkConst ``Body.expand) #[σ, τ, α, T, op]])
      g.assign (mkAppN (mkConst ``Body.Same.lift_ite) #[α, σ, op, cond, dec, a, b, T, sub])
      proveBody sub.mvarId!
      return
  if c == ``Body.bind && G.isAppOfArity ``Body.bind 5 && T.isAppOfArity ``Body.bind 5 then
    let a1 := G.getArg! 1; let a2 := G.getArg! 2; let G1 := G.getArg! 3; let G2 := G.getArg! 4
    let T1 := T.getArg! 3; let T2 := T.getArg! 4
    let sub1 ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``Body.SameHistories) #[a1, G1, mkAppN (mkConst ``Body.expand) #[σ, τ, a1, T1, op]])
    let bn := if G2.isLambda then G2.bindingName! else `v
    let sub2 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall bn .default a1
        (mkAppN (mkConst ``Body.SameHistories) #[a2, mkApp G2 (.bvar 0), mkAppN (mkConst ``Body.expand) #[σ, τ, a2, mkApp T2 (.bvar 0), op]]))
    g.assign (mkAppN (mkConst ``Body.Same.bind) #[a1, a2, σ, op, G1, G2, T1, T2, sub1, sub2])
    proveBody sub1.mvarId!
    prove sub2.mvarId!
  else if c == ``Body.bind then
    for sub in ← applyConst g ``Body.Same.bind do prove sub
  else if c == ``Body.lift && G.isAppOfArity ``Body.lift 3 && T.isAppOfArity ``Body.lift 3 && G.getArg! 2 == T.getArg! 2 then
    g.assign (mkAppN (mkConst ``Body.Same.lift) #[α, σ, op, T.getArg! 2])
  else if c == ``Body.lift then
    let gs ← applyConst g ``Body.Same.lift
    unless gs.isEmpty do throwError "lift against {G}"
  else if c == ``Body.read && T.getAppNumArgs == 3 then
    g.assign (mkAppN (mkConst ``Body.Same.read) #[σ, op, T.getArg! 1, T.getArg! 2])
  else if c == ``dite && G.isAppOfArity ``dite 5 && T.isAppOfArity ``dite 5 then
    let cond := T.getArg! 1; let dec := T.getArg! 2
    let Gt := G.getArg! 3; let Ge := G.getArg! 4; let Tt := T.getArg! 3; let Te := T.getArg! 4
    let sub1 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall `h .default cond
        (mkAppN (mkConst ``Body.SameHistories) #[α, mkApp Gt (.bvar 0), mkAppN (mkConst ``Body.expand) #[σ, τ, α, mkApp Tt (.bvar 0), op]]))
    let sub2 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall `h .default (mkNot cond)
        (mkAppN (mkConst ``Body.SameHistories) #[α, mkApp Ge (.bvar 0), mkAppN (mkConst ``Body.expand) #[σ, τ, α, mkApp Te (.bvar 0), op]]))
    g.assign (mkAppN (mkConst ``Body.Same.dite) #[α, σ, op, cond, dec, Gt, Ge, Tt, Te, sub1, sub2])
    prove sub1.mvarId!
    prove sub2.mvarId!
  else if c == ``dite then
    for sub in ← applyConst g ``Body.Same.dite do prove sub
  else if c == ``Body.mutual && G.isAppOfArity ``Body.mutual 7 && T.isAppOfArity ``Body.mutual 7 then
    let I := T.getArg! 1; let In := T.getArg! 2; let Out := T.getArg! 3
    let GM := G.getArg! 4; let TM := T.getArg! 4; let i₀ := T.getArg! 5; let x₀ := T.getArg! 6
    if let some m := TM.constName? then
      if isTwinCore m && (← getEnv).contains (sameName m) then
        g.assign (mkAppN (mkConst ``Body.Same.block) #[σ, op, I, In, Out, GM, TM, mkConst (sameName m), i₀, x₀])
        return
    let hTy := mkForall `i .default I
      (mkForall `x .default (mkApp In (.bvar 0))
        (mkAppN (mkConst ``MBody.Equiv) #[mkApp Out (.bvar 1), I, In, Out,
          mkApp2 GM (.bvar 1) (.bvar 0),
          mkAppN (mkConst ``MBody.expand) #[I, In, Out, σ, mkApp Out (.bvar 1), mkApp2 TM (.bvar 1) (.bvar 0), op]]))
    let sub ← mkFreshExprSyntheticOpaqueMVar hTy
    g.assign (mkAppN (mkConst ``Body.Same.block) #[σ, op, I, In, Out, GM, TM, sub, i₀, x₀])
    proveMembers sub.mvarId!
  else if c == ``Body.mutual then
    for sub in ← applyConst g ``Body.Same.block do proveMembers sub
  else if let some d ← casesMajor? T then
    proveCases g d
  else throwError "no comparison for {T} against {G}"

/-- `∀ i x, MBody.Equiv (GM i x) ((TM i x).expand op)`, member by member. -/
partial def proveMembers (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let .forallE _ dom _ _ := ty | throwError "not a family of members: {ty}"
  let dom ← whnf dom
  if dom.isConstOf ``Unit || dom.isConstOf ``PUnit then
    let .forallE n _ body bi := ty | unreachable!
    let u := if dom.isConstOf ``PUnit then dom.constLevels!.head! else Level.one
    let motive := Expr.lam n dom body bi
    let sub ← mkFreshExprSyntheticOpaqueMVar (body.instantiate1 (mkConst ``PUnit.unit [u])).headBeta
    prove sub.mvarId!
    g.assign (Expr.lam n dom (mkAppN (mkConst ``PUnit.casesOn [Level.zero, u]) #[motive, .bvar 0, ← instantiateMVars sub]) bi)
  else if dom.isAppOfArity ``Fin 1 then
    match ← evalNat dom.appArg! with
    | some 0 =>
      let gs ← applyConst g ``Body.Same.fin_zero
      unless gs.isEmpty do throwError "no members expected"
    | some _ =>
      let gs ← applyConst g ``Body.Same.fin_succ
      match gs with
      | [h0, hs] => prove h0; proveMembers hs
      | _ => throwError "unexpected member split"
    | none => throwError "a block over {dom}"
  else throwError "a block over {dom}"

/-- `MBody.Equiv G (T.expand op)`. -/
partial def proveMember (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let G ← norm ty.appFn!.appArg!
  let E0 := ty.appArg!
  let E ← if E0.isAppOf ``MBody.expand then pure E0
    else whnfHeadPred E0 fun e => return !e.isAppOf ``MBody.expand
  let g ← if E == E0 then pure g else g.change (mkApp ty.appFn! E) (checkDefEq := false)
  let I := E.getArg! 0; let In := E.getArg! 1; let Out := E.getArg! 2
  let σ := E.getArg! 3; let α := E.getArg! 4; let T ← norm (E.getArg! 5); let op := E.getArg! 6
  let g ← setSides g G T 5
  let some c := T.getAppFn.constName? | throwError "no local comparison for {T}"
  -- A block's member family and its members' local bodies are definitions of the cores' namespaces: unfold them.
  if isTwinCore c || isGenCore c then
    let some T' ← unfoldCore T | throwError "cannot unfold {T}"
    let G' ← if G.getAppFn.constName?.any fun n => isTwinCore n || isGenCore n then pure ((← unfoldCore G).getD G)
      else pure G
    return ← proveMember (← setSides g G' T' 5)
  if G.getAppFn.constName?.any isGenCore then
    if let some G' ← unfoldCore G then return ← proveMember (← setSides g G' T 5)
  if c == ``MBody.bind && G.isAppOfArity ``MBody.bind 8 && T.isAppOfArity ``MBody.bind 8 then
    let a1 := G.getArg! 4; let a2 := G.getArg! 5; let G1 := G.getArg! 6; let G2 := G.getArg! 7
    let T1 := T.getArg! 6; let T2 := T.getArg! 7
    let sub1 ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``MBody.Equiv) #[a1, I, In, Out, G1, mkAppN (mkConst ``MBody.expand) #[I, In, Out, σ, a1, T1, op]])
    let bn := if G2.isLambda then G2.bindingName! else `v
    let sub2 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall bn .default a1
        (mkAppN (mkConst ``MBody.Equiv) #[a2, I, In, Out, mkApp G2 (.bvar 0), mkAppN (mkConst ``MBody.expand) #[I, In, Out, σ, a2, mkApp T2 (.bvar 0), op]]))
    g.assign (mkAppN (mkConst ``MBody.Same.bind) #[a1, a2, I, In, Out, σ, op, G1, G2, T1, T2, sub1, sub2])
    proveMember sub1.mvarId!
    prove sub2.mvarId!
  else if c == ``MBody.bind then
    for sub in ← applyConst g ``MBody.Same.bind do prove sub
  else if c == ``MBody.ofBody then
    let B ← norm T.appArg!
    if G.isAppOfArity ``MBody.ofBody 6 && T.getAppNumArgs == 6 then
      let sub ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``Body.SameHistories) #[α, G.getArg! 5,
          mkAppN (mkConst ``Body.expand) #[σ, mkConst ``Leap.Host.Generated.signature, α, B, op]])
      g.assign (mkAppN (mkConst ``MBody.Same.ofBody) #[α, I, In, Out, σ, op, G.getArg! 5, B, sub])
      proveBody sub.mvarId!
    else if B.isAppOfArity ``Body.read 3 then
      let k := B.getArg! 1; let a := B.getArg! 2
      let sub ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``MBody.Equiv) #[α, I, In, Out, G,
          mkAppN (mkConst ``MBody.ofBody) #[mkConst ``Leap.Host.Generated.signature, I, In, Out, α, mkApp2 op k a]])
      g.assign (mkAppN (mkConst ``MBody.Same.read_struct) #[I, In, Out, σ, op, k, a, G, sub])
      proveOfBody sub.mvarId!
    else throwError "embedded {B} against {G}"
  else if c == ``MBody.call && G.isAppOfArity ``MBody.call 6 && T.isAppOfArity ``MBody.call 6 && G.getArg! 4 == T.getArg! 4 && G.getArg! 5 == T.getArg! 5 then
    g.assign (mkAppN (mkConst ``MBody.Same.call) #[I, In, Out, σ, op, T.getArg! 4, T.getArg! 5])
  else if c == ``MBody.call then
    let gs ← applyConst g ``MBody.Same.call
    unless gs.isEmpty do throwError "call against {G}"
  else if c == ``dite && G.isAppOfArity ``dite 5 && T.isAppOfArity ``dite 5 then
    let cond := T.getArg! 1; let dec := T.getArg! 2
    let Gt := G.getArg! 3; let Ge := G.getArg! 4; let Tt := T.getArg! 3; let Te := T.getArg! 4
    let sub1 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall `h .default cond
        (mkAppN (mkConst ``MBody.Equiv) #[α, I, In, Out, mkApp Gt (.bvar 0), mkAppN (mkConst ``MBody.expand) #[I, In, Out, σ, α, mkApp Tt (.bvar 0), op]]))
    let sub2 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall `h .default (mkNot cond)
        (mkAppN (mkConst ``MBody.Equiv) #[α, I, In, Out, mkApp Ge (.bvar 0), mkAppN (mkConst ``MBody.expand) #[I, In, Out, σ, α, mkApp Te (.bvar 0), op]]))
    g.assign (mkAppN (mkConst ``MBody.Same.dite) #[α, I, In, Out, σ, op, cond, dec, Gt, Ge, Tt, Te, sub1, sub2])
    prove sub1.mvarId!
    prove sub2.mvarId!
  else if c == ``dite then
    for sub in ← applyConst g ``MBody.Same.dite do prove sub
  else if let some d ← casesMajor? T then
    proveCases g d
  else throwError "no local comparison for {T} against {G}"

/-- `MBody.Equiv G (MBody.ofBody B)`: a local body against an embedded body of the same shape. -/
partial def proveOfBody (g : MVarId) : MetaM Unit := g.withContext do
  let (_, g) ← g.intros
  let ty ← instantiateMVars (← g.getType)
  let G ← norm ty.appFn!.appArg!
  let B ← norm ty.appArg!.appArg!
  if (← observing? (applyConst g ``MBody.Equiv.refl)).isSome then return
  let some c := B.getAppFn.constName? | throwError "no embedded comparison for {B}"
  let B' ← if c == ``Leap.Host.Twin.fineOp || isGenCore c then
      match ← unfoldCore B with
      | some B' => pure B'
      | none => throwError "cannot unfold {B}"
    else pure B
  let g ← g.replaceTargetDefEq (mkApp ty.appFn! (mkApp ty.appArg!.appFn! B'))
  let some c' := B'.getAppFn.constName? | throwError "no embedded comparison for {B'}"
  if c' == ``Body.bind then
    for sub in ← applyConst g ``MBody.Same.ofBody_bind do proveOfBody sub
  else if c' == ``dite then
    for sub in ← applyConst g ``MBody.Same.ofBody_dite do proveOfBody sub
  else if B'.getAppFn.constName? != B.getAppFn.constName? then
    proveOfBody g
  else throwError "embedded {B'} against {G}"

end

/-- A comparison `Body.SameHistories G (T.expand op)` or `MBody.Equiv G (T.expand op)`, by the shape the two sides
share. -/
elab "same_histories" : tactic => Tactic.liftMetaTactic fun g => do
  prove g
  return []

/-- The comparisons of the twin cores `mod` declares, in declaration order. -/
elab "derive_same_histories " mod:ident : command => liftTermElabM do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod.getId | throwError "{mod.getId} is not imported"
  let cores := DeriveBodies.coreExt.getState env
  let mut keyOf : Std.HashMap Name Expr := {}
  for ((inst, key), n) in cores.toList do
    if inst == `Twin then keyOf := keyOf.insert n key
  let mut done : Nat := 0
  let mut failed : Nat := 0
  for c in env.header.moduleData[idx.toNat]!.constNames do
    let some key := keyOf[c]? | continue
    if (← getEnv).contains (sameName c) then continue
    if cores[(`Generated, key)]?.isSome then
      if let some fn := key.getAppFn.constName? then
        let group ← DeriveBodies.mutualGroupOf fn
        if group.size > 1 then
          let base := group[0]!
          let membersS := sameName (`Leap.Host.Twin.Body ++ base) ++ `members
          unless (← getEnv).contains membersS do
            throwError "unproved mutual block {base} (missing {membersS})"
    -- A comparison that fails, runs out of heartbeats or recursion, is reported for its core alone.
    let proved ← tryCatchRuntimeEx
      (do
        -- A function the fine host lifts whole has no `Generated` core: its comparison is against the lifted call.
        let stmt ← forallTelescope (← inferType (mkConst c)) fun xs _ => do
          let expanded ← mkAppM ``Body.expand #[mkAppN (mkConst c) xs, mkConst ``Leap.Host.Twin.fineOp]
          let fine ← match cores[(`Generated, key)]? with
            | some gen => pure (mkAppN (mkConst gen) xs)
            | none => mkAppOptM ``Body.lift #[some (mkConst ``Leap.Host.Generated.signature), none, some (mkAppN key xs)]
          mkForallFVars xs (← mkAppM ``Body.SameHistories #[fine, expanded])
        let mvar ← mkFreshExprMVar stmt
        prove mvar.mvarId!
        let value ← instantiateMVars mvar
        if value.hasMVar then throwError "the comparison has metavariables"
        addDecl (.thmDecl (TheoremVal.mk ⟨sameName c, [], stmt⟩ value [sameName c]))
        pure true)
      fun e => do
        logError m!"{c}: {e.toMessageData}"
        pure false
    if proved then done := done + 1 else failed := failed + 1
  logInfo m!"{done} comparisons, {failed} failed"
  if failed > 0 then throwError "{failed} comparisons failed in {mod.getId}"


/-- Prove and declare `Same.<fⱼ>.member` for one member of a mutual block. -/
def deriveSameMutualMember (f0 : Name) (j : Nat) : MetaM Unit := do
  let fs ← DeriveBodies.mutualGroupOf f0
  let baseT := `Leap.Host.Twin.Body ++ fs[0]!
  let baseG := `Leap.Host.Generated.Body ++ fs[0]!
  let env ← getEnv
  unless env.contains (baseT ++ `members) && env.contains (baseG ++ `members) do
    throwError "missing mutual members for {f0}"
  let f := fs[j]!
  let tMem := `Leap.Host.Twin.Body ++ f ++ `member
  let gMem := `Leap.Host.Generated.Body ++ f ++ `member
  let sMem := sameName (`Leap.Host.Twin.Body ++ f) ++ `member
  if env.contains sMem then return
  let op := mkConst ``Leap.Host.Twin.fineOp
  let stmt ← forallTelescope (← inferType (mkConst tMem)) fun xs _ => do
    let expanded ← mkAppM ``MBody.expand #[mkAppN (mkConst tMem) xs, op]
    let fine := mkAppN (mkConst gMem) xs
    mkForallFVars xs (← mkAppM ``MBody.Equiv #[fine, expanded])
  let mvar ← mkFreshExprMVar stmt
  prove mvar.mvarId!
  let value ← instantiateMVars mvar
  if value.hasMVar then throwError "{tMem}: the member comparison has metavariables"
  addDecl (.thmDecl (TheoremVal.mk ⟨sMem, [], stmt⟩ value [sMem]))

/-- Prove and declare `Same.<f₀>.members` combining all member comparisons. -/
def deriveSameMutualFinish (f0 : Name) : MetaM Unit := do
  let fs ← DeriveBodies.mutualGroupOf f0
  let n := fs.size
  let baseT := `Leap.Host.Twin.Body ++ fs[0]!
  let baseG := `Leap.Host.Generated.Body ++ fs[0]!
  let baseS := sameName baseT
  let env ← getEnv
  unless env.contains (baseT ++ `members) && env.contains (baseG ++ `members) do
    throwError "missing mutual members for {f0}"
  if env.contains (baseS ++ `members) then return
  let op := mkConst ``Leap.Host.Twin.fineOp
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let gIn := mkConst (baseG ++ `In)
  let gMembers := mkConst (baseG ++ `members)
  let tMembers := mkConst (baseT ++ `members)
  let motive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp gIn i) fun x => do
      let expanded ← mkAppM ``MBody.expand #[mkApp (mkApp tMembers i) x, op]
      let fine := mkApp (mkApp gMembers i) x
      mkForallFVars #[x] (← mkAppM ``MBody.Equiv #[fine, expanded]))
  let stmt ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp motive i).headBeta
  let value ← instantiateMVars (← DeriveBodies.finFamily n motive
    (fs.map fun f => mkConst (sameName (`Leap.Host.Twin.Body ++ f) ++ `member)))
  if value.hasMVar then throwError "{baseT ++ `members}: the block comparison has metavariables"
  addDecl (.thmDecl (TheoremVal.mk ⟨baseS ++ `members, [], stmt⟩ value [baseS ++ `members]))

/-- Prove and declare `Same.<c>` for the named twin cores (and any unproved local callee cores in `mod`). -/
partial def deriveSameFor (mod : Name) (targets : Array Name) : MetaM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "{mod} is not imported"
  let cores := DeriveBodies.coreExt.getState env
  let mut keyOf : Std.HashMap Name Expr := {}
  for ((inst, key), n) in cores.toList do
    if inst == `Twin then keyOf := keyOf.insert n key
  let modCoreSet : Std.HashSet Name :=
    env.header.moduleData[idx.toNat]!.constNames.foldl (fun s c => if keyOf[c]?.isSome then s.insert c else s) {}
  let visited ← IO.mkRef ({} : Std.HashSet Name)
  let order ← IO.mkRef (#[] : Array Name)
  let rec visit (c : Name) : MetaM Unit := do
    if (← visited.get).contains c || (← getEnv).contains (sameName c) then return
    visited.modify (·.insert c)
    if let some v := ((← getEnv).find? c).bind (·.value?) then
      for u in v.getUsedConstants do
        if modCoreSet.contains u && u != c then visit u
    order.modify (·.push c)
  for f in targets do
    let c := `Leap.Host.Twin.Body ++ f
    unless modCoreSet.contains c do throwError "{c} is not a twin core declared in {mod}"
    visit c
  for c in ← order.get do
    if (← getEnv).contains (sameName c) then continue
    let some key := keyOf[c]? | continue
    let stmt ← forallTelescope (← inferType (mkConst c)) fun xs _ => do
      let expanded ← mkAppM ``Body.expand #[mkAppN (mkConst c) xs, mkConst ``Leap.Host.Twin.fineOp]
      let fine ← match cores[(`Generated, key)]? with
        | some gen => pure (mkAppN (mkConst gen) xs)
        | none => mkAppOptM ``Body.lift #[some (mkConst ``Leap.Host.Generated.signature), none, some (mkAppN key xs)]
      mkForallFVars xs (← mkAppM ``Body.SameHistories #[fine, expanded])
    let mvar ← mkFreshExprMVar stmt
    prove mvar.mvarId!
    let value ← instantiateMVars mvar
    if value.hasMVar then throwError "{c}: the comparison has metavariables"
    addDecl (.thmDecl (TheoremVal.mk ⟨sameName c, [], stmt⟩ value [sameName c]))

elab "derive_same_mutual_member " f0:ident j:num : command => liftTermElabM do
  deriveSameMutualMember (← realizeGlobalConstNoOverloadWithInfo f0) j.getNat

elab "derive_same_mutual_finish " f0:ident : command => liftTermElabM do
  deriveSameMutualFinish (← realizeGlobalConstNoOverloadWithInfo f0)

elab "derive_same_for " mod:ident fs:(ppSpace ident)* : command => liftTermElabM do
  let nms ← fs.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  deriveSameFor mod.getId nms

end Leap.Host.SameCores
