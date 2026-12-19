module

public meta import Lean
public import LeapRefinement.Host.FilePublication
public import LeapRefinement.Host.Twin.Reads

/-! Derives `NoBufErrOn` for `Twin` bodies rooted at `snapshot.write_staged` (including monomorphized
`snapshot.encode.*` and `flat.writer.*` callees) without hardcoding monomorphization suffixes. -/

public meta section

open Lean Elab Command Meta Term
open Leap.Host.FilePublication Leap.Host.Occurrence

namespace Leap.Host.NoBufErr

def isIoResult (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity `Aeneas.Std.core.result.Result 2 &&
    e.appArg!.consumeMData.isConstOf `core.io.error.Error

/-- Canonical ok-predicate for return type `α`. -/
partial def okPredFor (α : Expr) : MetaM (Expr × Bool) := do
  let α ← whnfD α
  if isIoResult α then
    let a := α.appFn!.appArg!
    let b := α.appArg!
    return (Expr.lam `r α (mkApp3 (.const ``resOk []) a b (.bvar 0)) .default, true)
  if α.isAppOfArity ``Prod 2 then
    let fst := α.appFn!.appArg!
    let snd := α.appArg!
    if isIoResult fst then
      let a := fst.appFn!.appArg!
      let b := fst.appArg!
      let proj := mkApp3 (.const ``Prod.fst [0, 0]) fst snd (.bvar 0)
      return (Expr.lam `r α (mkApp3 (.const ``resOk []) a b proj) .default, true)
  if α.isAppOfArity ``Sum 2 then
    let inlTy := α.appFn!.appArg!
    let inrTy := α.appArg!
    let (pInl, hasInl) ← okPredFor inlTy
    let (pInr, hasInr) ← okPredFor inrTy
    if hasInl || hasInr then
      let motive := Expr.lam `_ α (.sort .zero) .default
      let body := mkAppN (.const ``Sum.casesOn [1, 0, 0]) #[inlTy, inrTy, motive, .bvar 0, pInl, pInr]
      return (Expr.lam `s α body .default, true)
  return (Expr.lam `_ α (.const ``True []) .default, false)

def isBufSiteName (c : Name) : Bool :=
  c == `Leap.Statement.PureSite.bufWriteAll ||
  c == `Leap.Statement.PureSite.bufSeek ||
  c == `Leap.Statement.PureSite.bufFlush ||
  c == `Leap.Statement.PureSite.bufStreamPosition

def twinReadsName (core : Name) : Name :=
  `Leap.Host.Twin.Reads ++ core.replacePrefix `Leap.Host.Twin.Body .anonymous

/-- Check whether `Twin` body `fn` has a `Reads` theorem whose `sites` list contains no `buf*` site. -/
def hasNonBufReadsThm (env : Environment) (fn : Name) : Option (Name × Expr) := do
  let rnm := twinReadsName fn
  let snm := rnm ++ `sites
  guard (env.contains rnm)
  let some (.defnInfo sd) := env.find? snm | none
  guard (!sd.value.getUsedConstants.any isBufSiteName)
  return (rnm, sd.value)

/-- Build `AllP (fun s => nonBufSite s = true) sitesExpr` by structural recursion over a ground list of `PureSite`. -/
partial def buildAllPNonBuf (sitesExpr : Expr) : MetaM Expr := do
  let e := sitesExpr.consumeMData
  let p := Expr.lam `s (.const `Leap.Statement.PureSite [])
    (← mkEq (mkApp (.const ``nonBufSite []) (.bvar 0)) (.const ``true [])) .default
  if e.isAppOfArity ``List.nil 1 then
    return mkApp2 (.const ``AllP.nil []) (.const `Leap.Statement.PureSite []) p
  if e.isAppOfArity ``List.cons 3 then
    let head := e.appFn!.appArg!
    let tail := e.appArg!
    let pfHead ← mkEqRefl (.const ``true [])
    let pfTail ← buildAllPNonBuf tail
    return mkAppN (.const ``AllP.cons []) #[.const `Leap.Statement.PureSite [], p, head, tail, pfHead, pfTail]
  throwError "buildAllPNonBuf: unexpected site list expression {e}"

/-- Collect all `Leap.Host.Twin.Body.*` callees reachable from `root` that are NOT solved by `hasNonBufReadsThm`,
in post-order (callees before callers). -/
partial def collectBufBodies (env : Environment) (root : Name) : Array Name := Id.run do
  let rec visit (n : Name) (vis : NameSet) (ord : Array Name) : NameSet × Array Name :=
    if vis.contains n then (vis, ord)
    else if (hasNonBufReadsThm env n).isSome then (vis.insert n, ord)
    else
      let vis := vis.insert n
      match env.find? n with
      | some (.defnInfo d) =>
        let (vis, ord) := d.value.getUsedConstants.foldl (init := (vis, ord)) fun (v, o) c =>
          if (`Leap.Host.Twin.Body).isPrefixOf c && !v.contains c then visit c v o else (v, o)
        (vis, ord.push n)
      | _ => (vis, ord)
  (visit root {} #[]).2

def lemmaNameFor (fn : Name) : Name :=
  `_private.Leap.Host.NoBufErr ++ fn ++ `noBufErr

/-- Syntactic pure `MetaM` prover for `∀ a, expr = ok a → ¬ Q a` without expensive tactic unification. -/
partial def proveNotOkExpr (expr Q : Expr) (negFVar : Option (Expr × Expr)) : MetaM Expr := do
  let e := expr.consumeMData
  -- Unwrap `let` bindings
  if let .letE n ty val body _ := e then
    return ← withLetDecl n ty val fun x => do
      let pf ← proveNotOkExpr (body.instantiate1 x) Q negFVar
      mkLetFVars #[x] pf
  -- Unwrap `have` (non-dependent let or beta-redex)
  if e.isApp && e.getAppFn.isLambda then
    return ← proveNotOkExpr e.headBeta Q negFVar
  -- Unfold Lean `match` matchers (e.g. `let (r2, w3) := a; match r2 with ...`)
  if let .const c us := e.getAppFn then
    if isMatcherCore (← getEnv) c then
      if let some (.defnInfo d) := (← getEnv).find? c then
        let e' := (d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs
        return ← proveNotOkExpr e' Q negFVar
  -- `@Aeneas.Std.uncurry α β (Result γ) f p`
  if e.isAppOfArity `Aeneas.Std.uncurry 5 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let bTy := args[1]!
    let f := args[3]!
    let p := args[4]!
    if isIoResult aTy then
      if let some (hn, _) := negFVar then
        let rA := aTy.appFn!.appArg!
        let rB := aTy.appArg!
        let pfF ← withLocalDeclD `x aTy fun x => do
          withLocalDeclD `y bTy fun y => do
            let hxTy := mkNot (mkApp3 (.const ``resOk []) rA rB x)
            withLocalDeclD `hx hxTy fun hx => do
              let pf ← proveNotOkExpr (f.beta #[x, y]) Q (some (hx, x))
              mkLambdaFVars #[x, y, hx] pf
        let outTy := (← whnfD (← inferType e)).appArg!
        return mkAppN (.const ``notOk_uncurry_res []) #[rA, rB, bTy, outTy, f, p, Q, hn, pfF]
    let pfF ← withLocalDeclD `x aTy fun x => do
      withLocalDeclD `y bTy fun y => do
        let pf ← proveNotOkExpr (f.beta #[x, y]) Q negFVar
        mkLambdaFVars #[x, y] pf
    let outTy := (← whnfD (← inferType e)).appArg!
    return mkAppN (.const ``notOk_uncurry []) #[aTy, bTy, outTy, f, p, Q, pfF]
  -- `Bind.bind ... mx f` or `Aeneas.Std.bind mx f`
  if e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity `Aeneas.Std.bind 4 then
    let args := e.getAppArgs
    let isAeneas := e.isAppOfArity `Aeneas.Std.bind 4
    let (aTy, bTy, mx, f) := if isAeneas then (args[0]!, args[1]!, args[2]!, args[3]!) else (args[2]!, args[3]!, args[4]!, args[5]!)
    let (pPred, nontrivial) ← okPredFor aTy
    if nontrivial then
      if let some pfMx ← (try pure (some (← proveNotOkExpr mx pPred negFVar)) catch _ => pure none) then
        let pfF ← withLocalDeclD `x aTy fun x => do
          withLocalDeclD `hx (mkNot (pPred.beta #[x])) fun hx => do
            let aTyD ← whnfD aTy
            let target := if aTyD.isAppOfArity ``Prod 2 && isIoResult aTyD.appFn!.appArg! then
              mkApp3 (.const ``Prod.fst [0, 0]) aTyD.appFn!.appArg! aTyD.appArg! x
            else x
            mkLambdaFVars #[x, hx] (← proveNotOkExpr (f.beta #[x]) Q (some (hx, target)))
        let nm := if isAeneas then ``notOk_aeneas_bind_guard else ``notOk_bind_guard
        return mkAppN (.const nm []) #[aTy, bTy, mx, f, pPred, Q, pfMx, pfF]
    let pfF ← withLocalDeclD `x aTy fun x => do
      mkLambdaFVars #[x] (← proveNotOkExpr (f.beta #[x]) Q negFVar)
    let nm := if isAeneas then ``notOk_aeneas_bind else ``notOk_bind
    return mkAppN (.const nm []) #[aTy, bTy, mx, f, Q, pfF]
  -- `Result.casesOn r fOk fErr` where `negFVar = some (hn, r)`
  if e.isAppOfArity `Aeneas.Std.core.result.Result.casesOn 6 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let bTy := args[1]!
    let scrut := args[3]!
    let fOk := args[4]!
    let fErr := args[5]!
    if let some (hn, scrutNeg) := negFVar then
      if ← isDefEq scrut scrutNeg then
        let pfErr ← withLocalDeclD `errV bTy fun errV => do
          mkLambdaFVars #[errV] (← proveNotOkExpr (fErr.beta #[errV]) Q negFVar)
        let outTy := (← whnfD (← inferType e)).appArg!
        return mkAppN (.const ``notOk_result_cases []) #[aTy, bTy, outTy, scrut, fOk, fErr, Q, hn, pfErr]
  -- `Sum.casesOn s fInl fInr`
  if e.isAppOfArity ``Sum.casesOn 6 then
    let args := e.getAppArgs
    let scrut := args[3]!
    let fInl := args[4]!
    let fInr := args[5]!
    let scrutTy ← whnfD (← inferType scrut)
    let inlTy := scrutTy.appFn!.appArg!
    let inrTy := scrutTy.appArg!
    if let some (hn, scrutNeg) := negFVar then
      if ← isDefEq scrut scrutNeg then
        let (pInl, hasInl) ← okPredFor inlTy
        let (pInr, hasInr) ← okPredFor inrTy
        let outTy := (← whnfD (← inferType e)).appArg!
        let mkBranch (ty pred : Expr) (hasPred : Bool) (branch : Expr) : MetaM Expr :=
          withLocalDeclD `v ty fun v => do
            let hvTy := mkNot (pred.beta #[v])
            withLocalDeclD `hv hvTy fun hv => do
              if !hasPred then
                let goalTy ← withLocalDeclD `c outTy fun c => do
                  let eqTy ← mkEq (branch.beta #[v]) (mkApp2 (.const ``Aeneas.Std.Result.ok [0]) outTy c)
                  withLocalDeclD `_ eqTy fun he => do
                    mkForallFVars #[c, he] (mkNot (mkApp Q c))
                let absurdPf := mkApp2 (.const ``False.elim [0]) goalTy (mkApp hv (.const ``trivial []))
                mkLambdaFVars #[v, hv] absurdPf
              else
                let target := if ty.isAppOfArity ``Prod 2 && isIoResult ty.appFn!.appArg! then
                  mkApp3 (.const ``Prod.fst [0, 0]) ty.appFn!.appArg! ty.appArg! v
                else v
                mkLambdaFVars #[v, hv] (← proveNotOkExpr (branch.beta #[v]) Q (some (hv, target)))
        let pfInl ← mkBranch inlTy pInl hasInl fInl
        let pfInr ← mkBranch inrTy pInr hasInr fInr
        return mkAppN (.const ``notOk_sum_cases []) #[inlTy, inrTy, outTy, scrut, fInl, fInr, pInl, pInr, Q, hn, pfInl, pfInr]
  -- `Aeneas.Std.Result.ok val`
  if e.isAppOfArity ``Aeneas.Std.Result.ok 2 then
    let α := e.appFn!.appArg!
    let val := e.appArg!
    return ← withLocalDeclD `a α fun a => do
      let eqTy ← mkEq e (mkApp2 (.const ``Aeneas.Std.Result.ok [0]) α a)
      withLocalDeclD `hv eqTy fun hv => do
        let heq ← mkAppM ``Aeneas.Std.Result.ok_injective #[hv]
        -- Goal: ¬ Q a, given heq : val = a
        -- Reduce `Q val`!
        let qVal ← whnf (Q.beta #[val])
        let pfNotQVal ←
          if qVal.isConstOf ``False then
            pure (Expr.lam `h (.const ``False []) (.bvar 0) .default)
          else if let some (hn, _) := negFVar then
            if ← isDefEq (mkNot qVal) (← inferType hn) then
              pure hn
            else
              throwError "proveNotOkExpr: Q val = {qVal} does not match hn : {← inferType hn}\nval = {val}\nQ = {Q}"
          else
            throwError "proveNotOkExpr: Q val = {qVal} is not False (val = {val})"
        -- Transport `¬ Q val` along `heq : val = a` to `¬ Q a`
        let motive := Expr.lam `x α (mkNot (mkApp Q (.bvar 0))) .default
        let pf ← mkAppOptM ``Eq.ndrec #[some α, some val, some motive, some pfNotQVal, some a, some heq]
        mkLambdaFVars #[a, hv] pf
  throwError "proveNotOkExpr: unsupported lift expr (fn={e.getAppFn}, nargs={e.getAppNumArgs})
{e}
for Q = {Q}"

/-- Prove `NeverOk (Body.lift expr) Q` (or `MNeverOk spec (MBody.lift expr) Q`). -/
def proveNeverOkLift (e Q : Expr) (isMBody : Bool) (specOpt : Option Expr)
    (negFVar : Option (Expr × Expr)) : TermElabM Expr := do
  let args := e.getAppArgs
  if isMBody then
    let iTy := args[1]!
    let inFam := args[2]!
    let outFam := args[3]!
    let α := args[4]!
    let expr := args[5]!
    let some spec := specOpt | throwError "proveNeverOkLift: missing spec"
    let pf ← proveNotOkExpr expr Q negFVar
    return mkAppN (.const ``MNeverOk.lift []) #[iTy, inFam, outFam, spec, α, expr, Q, pf]
  else
    let α := args[1]!
    let expr := args[2]!
    let pf ← proveNotOkExpr expr Q negFVar
    return mkAppN (.const ``NeverOk.lift []) #[α, expr, Q, pf]

/-- Synthesize a proof of `NeverOk e Q` (or `MNeverOk spec e Q`). -/
partial def synthNeverOk (e Q : Expr) (isMBody : Bool) (specOpt : Option Expr)
    (negFVar : Option (Expr × Expr)) : TermElabM Expr := do
  let e := e.consumeMData
  if let .letE n ty val body _ := e then
    return ← withLetDecl n ty val fun x => do
      let pf ← synthNeverOk (body.instantiate1 x) Q isMBody specOpt negFVar
      mkLetFVars #[x] pf
  -- Result.casesOn
  if e.isAppOfArity `Aeneas.Std.core.result.Result.casesOn 6 then
    let args := e.getAppArgs
    let scrut := args[3]!
    let fOk := args[4]!
    let fErr := args[5]!
    let scrutTy ← inferType scrut
    let aTy := scrutTy.appFn!.appArg!
    let bTy := scrutTy.appArg!
    if let some (hn, scrutNeg) := negFVar then
      if ← isDefEq scrut scrutNeg then
        let pfErr ← withLocalDeclD `errVal bTy fun b => do
          mkLambdaFVars #[b] (← synthNeverOk (fErr.beta #[b]) Q isMBody specOpt none)
        if isMBody then
          return ← mkAppOptM ``MNeverOk.result_cases_of_not_ok #[none, none, none, specOpt, none, none, none, some scrut, some fOk, some fErr, some Q, some hn, some pfErr]
        else
          return ← mkAppOptM ``NeverOk.result_cases_of_not_ok #[none, none, none, some scrut, some fOk, some fErr, some Q, some hn, some pfErr]
    let pfOk ← withLocalDeclD `okVal aTy fun a => do
      mkLambdaFVars #[a] (← synthNeverOk (fOk.beta #[a]) Q isMBody specOpt negFVar)
    let pfErr ← withLocalDeclD `errVal bTy fun b => do
      mkLambdaFVars #[b] (← synthNeverOk (fErr.beta #[b]) Q isMBody specOpt negFVar)
    if isMBody then
      return ← mkAppOptM ``MNeverOk.result_cases #[none, none, none, specOpt, none, none, none, some scrut, some fOk, some fErr, some Q, some pfOk, some pfErr]
    else
      return ← mkAppOptM ``NeverOk.result_cases #[none, none, none, some scrut, some fOk, some fErr, some Q, some pfOk, some pfErr]
  -- Sum.casesOn
  if e.isAppOfArity ``Sum.casesOn 6 then
    let args := e.getAppArgs
    let scrut := args[3]!
    let fInl := args[4]!
    let fInr := args[5]!
    let scrutTy ← whnfD (← inferType scrut)
    let inlTy := scrutTy.appFn!.appArg!
    let inrTy := scrutTy.appArg!
    if let some (hn, scrutNeg) := negFVar then
      if ← isDefEq scrut scrutNeg then
        let (pInl, hasInl) ← okPredFor inlTy
        let (pInr, hasInr) ← okPredFor inrTy
        let mkBranch (ty pred : Expr) (hasPred : Bool) (branch : Expr) : TermElabM Expr :=
          withLocalDeclD `v ty fun v => do
            let hvTy := mkNot (pred.beta #[v])
            withLocalDeclD `hv hvTy fun hv => do
              if !hasPred then
                let b := branch.beta #[v]
                let goalTy ← if isMBody then
                  mkAppOptM ``MNeverOk #[none, none, none, specOpt, none, some b, some Q]
                else
                  mkAppOptM ``NeverOk #[none, some b, some Q]
                let absurdPf := mkApp2 (.const ``False.elim [0]) goalTy (mkApp hv (.const ``trivial []))
                mkLambdaFVars #[v, hv] absurdPf
              else
                let target := if ty.isAppOfArity ``Prod 2 && isIoResult ty.appFn!.appArg! then
                  mkApp3 (.const ``Prod.fst [0, 0]) ty.appFn!.appArg! ty.appArg! v
                else v
                mkLambdaFVars #[v, hv] (← synthNeverOk (branch.beta #[v]) Q isMBody specOpt (some (hv, target)))
        let pfInl ← mkBranch inlTy pInl hasInl fInl
        let pfInr ← mkBranch inrTy pInr hasInr fInr
        if isMBody then
          return ← mkAppOptM ``MNeverOk.sum_cases_of_not #[none, none, none, specOpt, some inlTy, some inrTy, none, some scrut, some fInl, some fInr, some pInl, some pInr, some Q, some hn, some pfInl, some pfInr]
        else
          return ← mkAppOptM ``NeverOk.sum_cases_of_not #[some inlTy, some inrTy, none, some scrut, some fInl, some fInr, some pInl, some pInr, some Q, some hn, some pfInl, some pfInr]
  -- Body.bind / MBody.bind
  if (!isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.bind 5) ||
     (isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.bind 8) then
    let args := e.getAppArgs
    let (aTy, b, g) := if isMBody then (args[4]!, args[6]!, args[7]!) else (args[1]!, args[3]!, args[4]!)
    let (pPred, nontrivial) ← okPredFor aTy
    if nontrivial then
      if let some pfB ← (try pure (some (← synthNeverOk b pPred isMBody specOpt negFVar)) catch _ => pure none) then
        let pfG ← withLocalDeclD `x aTy fun x => do
          withLocalDeclD `hx (mkNot (pPred.beta #[x])) fun hx => do
            let aTyD ← whnfD aTy
            let target := if aTyD.isAppOfArity ``Prod 2 && isIoResult aTyD.appFn!.appArg! then
              mkApp3 (.const ``Prod.fst [0, 0]) aTyD.appFn!.appArg! aTyD.appArg! x
            else x
            mkLambdaFVars #[x, hx] (← synthNeverOk (g.beta #[x]) Q isMBody specOpt (some (hx, target)))
        if isMBody then
          return ← mkAppOptM ``MNeverOk.bind_guard #[none, none, none, specOpt, none, none, some b, some g, some pPred, some Q, some pfB, some pfG]
        else
          return ← mkAppOptM ``NeverOk.bind_guard #[none, none, some b, some g, some pPred, some Q, some pfB, some pfG]
    let pfG ← withLocalDeclD `x aTy fun x => do
      mkLambdaFVars #[x] (← synthNeverOk (g.beta #[x]) Q isMBody specOpt negFVar)
    if isMBody then
      return ← mkAppOptM ``MNeverOk.bind #[none, none, none, specOpt, none, none, some b, some g, some Q, some pfG]
    else
      return ← mkAppOptM ``NeverOk.bind #[none, none, some b, some g, some Q, some pfG]
  -- Body.lift / MBody.lift
  if !isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.lift 3 then
    return ← proveNeverOkLift e Q false none negFVar
  if isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.lift 6 then
    return ← proveNeverOkLift e Q true specOpt negFVar
  -- MBody.ofBody
  if isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.ofBody 6 then
    let pf ← synthNeverOk e.appArg! Q false none negFVar
    return ← mkAppOptM ``MNeverOk.ofBody #[none, none, none, specOpt, none, some e.appArg!, some Q, some pf]
  -- dite
  if e.isAppOfArity ``dite 5 then
    let args := e.getAppArgs
    let prop := args[1]!
    let tBr := args[3]!
    let eBr := args[4]!
    let pfT ← withLocalDeclD `h prop fun h => do
      mkLambdaFVars #[h] (← synthNeverOk (tBr.beta #[h]) Q isMBody specOpt negFVar)
    let pfE ← withLocalDeclD `h (mkNot prop) fun h => do
      mkLambdaFVars #[h] (← synthNeverOk (eBr.beta #[h]) Q isMBody specOpt negFVar)
    if isMBody then
      return ← mkAppOptM ``MNeverOk.dite #[none, none, none, specOpt, none, some prop, some args[2]!, some tBr, some eBr, some Q, some pfT, some pfE]
    else
      return ← mkAppOptM ``NeverOk.dite #[none, some prop, some args[2]!, some tBr, some eBr, some Q, some pfT, some pfE]
  throwError "synthNeverOk: unsupported expression\n{e}\nfor Q = {Q}\nnegFVar = {negFVar.map (·.2)}"

/-- Synthesize a proof of `NoBufErrOn e Q` (or `MNoBufErrOn spec e Q`). -/
partial def synthNoBufErr (e Q : Expr) (isMBody : Bool)
    (specOpt : Option Expr) (pFamilyOpt : Option Expr) : TermElabM Expr := do
  let e := e.consumeMData
  if let .letE n ty val body _ := e then
    return ← withLetDecl n ty val fun x => do
      let pf ← synthNoBufErr (body.instantiate1 x) Q isMBody specOpt pFamilyOpt
      mkLetFVars #[x] pf
  -- Body.lift / MBody.lift
  if !isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.lift 3 then
    return ← mkAppOptM ``NoBufErrOn.lift #[none, some e.appArg!, some Q]
  if isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.lift 6 then
    return ← mkAppOptM ``MNoBufErrOn.lift #[none, none, none, specOpt, none, some e.appArg!, some Q]
  -- Body.read
  if !isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.read 3 then
    let args := e.getAppArgs
    let site := args[1]!
    let arg := args[2]!
    let siteNm := site.getAppFn.constName!
    if siteNm == `Leap.Statement.PureSite.bufWriteAll then
      return ← mkAppM ``NoBufErrOn.read_bufWriteAll #[arg]
    else if siteNm == `Leap.Statement.PureSite.bufSeek then
      return ← mkAppM ``NoBufErrOn.read_bufSeek #[arg]
    else if siteNm == `Leap.Statement.PureSite.bufFlush then
      return ← mkAppM ``NoBufErrOn.read_bufFlush #[arg]
    else if siteNm == `Leap.Statement.PureSite.bufStreamPosition then
      return ← mkAppM ``NoBufErrOn.read_bufStreamPosition #[arg]
    else
      return ← mkAppOptM ``NoBufErrOn.read_nonBuf #[some site, some arg, some (← mkEqRefl (.const ``true [])), some Q]
  -- MBody.ofBody
  if isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.ofBody 6 then
    let b := e.appArg!
    let pf ← synthNoBufErr b Q false none none
    return ← mkAppOptM ``MNoBufErrOn.ofBody #[none, none, none, specOpt, none, some b, some Q, some pf]
  -- MBody.call
  if isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.call 6 then
    let args := e.getAppArgs
    let j := args[4]!
    let arg := args[5]!
    return ← mkAppOptM ``MNoBufErrOn.call #[some args[1]!, some args[2]!, some args[3]!, pFamilyOpt, some j, some arg]
  -- Body.bind / MBody.bind
  if (!isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.bind 5) ||
     (isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.bind 8) then
    let args := e.getAppArgs
    let (aTy, b, g) := if isMBody then (args[4]!, args[6]!, args[7]!) else (args[1]!, args[3]!, args[4]!)
    let (pPred, nontrivial) ← okPredFor aTy
    let bCore := if isMBody && b.consumeMData.isAppOfArity `Leap.Host.Occurrence.MBody.ofBody 6 then b.consumeMData.appArg! else b
    let bHead := bCore.consumeMData.getAppFn
    let bIsNonBuf :=
      (!isMBody && b.consumeMData.isAppOfArity `Leap.Host.Occurrence.Body.lift 3) ||
      (isMBody && b.consumeMData.isAppOfArity `Leap.Host.Occurrence.MBody.lift 6) ||
      (bCore.consumeMData.isAppOfArity `Leap.Host.Occurrence.Body.read 3 &&
        !(isBufSiteName bCore.consumeMData.getAppArgs[1]!.getAppFn.constName!)) ||
      (bHead.isConst && (hasNonBufReadsThm (← getEnv) bHead.constName!).isSome)
    if !nontrivial || bIsNonBuf then
      let truePred := Expr.lam `_ aTy (.const ``True []) .default
      let pfB ← synthNoBufErr b truePred isMBody specOpt pFamilyOpt
      let pfG ← withLocalDeclD `a aTy fun a => do
        mkLambdaFVars #[a] (← synthNoBufErr (g.beta #[a]) Q isMBody specOpt pFamilyOpt)
      if isMBody then
        return ← mkAppOptM ``MNoBufErrOn.bind_true #[none, none, none, specOpt, none, none, some b, some g, some Q, some pfB, some pfG]
      else
        return ← mkAppOptM ``NoBufErrOn.bind_true #[none, none, some b, some g, some Q, some pfB, some pfG]
    else
      let pfB ← synthNoBufErr b pPred isMBody specOpt pFamilyOpt
      let pfOk ← withLocalDeclD `a aTy fun a => do
        withLocalDeclD `hpa (pPred.beta #[a]) fun hpa => do
          mkLambdaFVars #[a, hpa] (← synthNoBufErr (g.beta #[a]) Q isMBody specOpt pFamilyOpt)
      let pfErr ← withLocalDeclD `a aTy fun a => do
        withLocalDeclD `hnpa (mkNot (pPred.beta #[a])) fun hnpa => do
          let aTyD ← whnfD aTy
          let scrutNeg :=
            if isIoResult aTyD then a
            else if aTyD.isAppOfArity ``Prod 2 then
              mkApp3 (.const ``Prod.fst [0, 0]) aTyD.appFn!.appArg! aTyD.appArg! a
            else a
          mkLambdaFVars #[a, hnpa] (← synthNeverOk (g.beta #[a]) Q isMBody specOpt (some (hnpa, scrutNeg)))
      if isMBody then
        return ← mkAppOptM ``MNoBufErrOn.bind_guard #[none, none, none, specOpt, none, none, some b, some g, some pPred, some Q, some pfB, some pfOk, some pfErr]
      else
        return ← mkAppOptM ``NoBufErrOn.bind_guard #[none, none, some b, some g, some pPred, some Q, some pfB, some pfOk, some pfErr]
  -- dite
  if e.isAppOfArity ``dite 5 then
    let args := e.getAppArgs
    let prop := args[1]!
    let tBr := args[3]!
    let eBr := args[4]!
    let pfT ← withLocalDeclD `h prop fun h => do
      mkLambdaFVars #[h] (← synthNoBufErr (tBr.beta #[h]) Q isMBody specOpt pFamilyOpt)
    let pfE ← withLocalDeclD `h (mkNot prop) fun h => do
      mkLambdaFVars #[h] (← synthNoBufErr (eBr.beta #[h]) Q isMBody specOpt pFamilyOpt)
    if isMBody then
      return ← mkAppOptM ``MNoBufErrOn.dite #[none, none, none, specOpt, none, some prop, some args[2]!, some tBr, some eBr, some Q, some pfT, some pfE]
    else
      return ← mkAppOptM ``NoBufErrOn.dite #[none, some prop, some args[2]!, some tBr, some eBr, some Q, some pfT, some pfE]
  -- Result.casesOn
  if e.isAppOfArity `Aeneas.Std.core.result.Result.casesOn 6 then
    let args := e.getAppArgs
    let scrut := args[3]!
    let fOk := args[4]!
    let fErr := args[5]!
    let scrutTy ← inferType scrut
    let aTy := scrutTy.appFn!.appArg!
    let bTy := scrutTy.appArg!
    let pfOk ← withLocalDeclD `a aTy fun a => do
      mkLambdaFVars #[a] (← synthNoBufErr (fOk.beta #[a]) Q isMBody specOpt pFamilyOpt)
    let pfErr ← withLocalDeclD `b bTy fun b => do
      mkLambdaFVars #[b] (← synthNoBufErr (fErr.beta #[b]) Q isMBody specOpt pFamilyOpt)
    if isMBody then
      return ← mkAppOptM ``MNoBufErrOn.result_cases #[none, none, none, specOpt, none, none, none, some scrut, some fOk, some fErr, some Q, some pfOk, some pfErr]
    else
      return ← mkAppOptM ``NoBufErrOn.result_cases #[none, none, none, some scrut, some fOk, some fErr, some Q, some pfOk, some pfErr]
  -- Option.casesOn
  if e.isAppOfArity ``Option.casesOn 5 then
    let args := e.getAppArgs
    let scrut := args[2]!
    let fNone := args[3]!
    let fSome := args[4]!
    let scrutTy ← inferType scrut
    let aTy := scrutTy.appArg!
    let pfNone ← synthNoBufErr fNone Q isMBody specOpt pFamilyOpt
    let pfSome ← withLocalDeclD `a aTy fun a => do
      mkLambdaFVars #[a] (← synthNoBufErr (fSome.beta #[a]) Q isMBody specOpt pFamilyOpt)
    if isMBody then
      return ← mkAppOptM ``MNoBufErrOn.option_cases #[none, none, none, specOpt, none, none, some scrut, some fNone, some fSome, some Q, some pfNone, some pfSome]
    else
      return ← mkAppOptM ``NoBufErrOn.option_cases #[none, none, some scrut, some fNone, some fSome, some Q, some pfNone, some pfSome]
  -- Sum.casesOn
  if e.isAppOfArity ``Sum.casesOn 6 then
    let args := e.getAppArgs
    let scrut := args[3]!
    let fInl := args[4]!
    let fInr := args[5]!
    let scrutTy ← inferType scrut
    let aTy := scrutTy.appFn!.appArg!
    let bTy := scrutTy.appArg!
    let pfInl ← withLocalDeclD `a aTy fun a => do
      mkLambdaFVars #[a] (← synthNoBufErr (fInl.beta #[a]) Q isMBody specOpt pFamilyOpt)
    let pfInr ← withLocalDeclD `b bTy fun b => do
      mkLambdaFVars #[b] (← synthNoBufErr (fInr.beta #[b]) Q isMBody specOpt pFamilyOpt)
    if isMBody then
      return ← mkAppOptM ``MNoBufErrOn.sum_cases #[none, none, none, specOpt, none, none, none, some scrut, some fInl, some fInr, some Q, some pfInl, some pfInr]
    else
      return ← mkAppOptM ``NoBufErrOn.sum_cases #[none, none, none, some scrut, some fInl, some fInr, some Q, some pfInl, some pfInr]
  -- Ordering.casesOn
  if e.isAppOfArity ``Ordering.casesOn 5 then
    let args := e.getAppArgs
    let scrut := args[1]!
    let flt := args[2]!
    let feq := args[3]!
    let fgt := args[4]!
    let pfLt ← synthNoBufErr flt Q isMBody specOpt pFamilyOpt
    let pfEq ← synthNoBufErr feq Q isMBody specOpt pFamilyOpt
    let pfGt ← synthNoBufErr fgt Q isMBody specOpt pFamilyOpt
    if isMBody then
      return ← mkAppOptM ``MNoBufErrOn.ordering_cases #[none, none, none, specOpt, none, some scrut, some flt, some feq, some fgt, some Q, some pfLt, some pfEq, some pfGt]
    else
      return ← mkAppOptM ``NoBufErrOn.ordering_cases #[none, some scrut, some flt, some feq, some fgt, some Q, some pfLt, some pfEq, some pfGt]
  -- Body.mutual
  if !isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.mutual 7 then
    let args := e.getAppArgs
    let iTy := args[1]!
    let inFam := args[2]!
    let outFam := args[3]!
    let bodies := args[4]!
    let i0 := args[5]!
    let x0 := args[6]!
    let pFam ← withLocalDeclD `i iTy fun i => do
      let outI ← whnfD (outFam.beta #[i])
      let (pI, _) ← okPredFor outI
      mkLambdaFVars #[i] pI
    let spec ← withLocalDeclD `i iTy fun i => do
      withLocalDeclD `x (inFam.beta #[i]) fun x => do
        let pI := pFam.beta #[i]
        mkLambdaFVars #[i, x] (← mkAppM ``bufOkSpec #[pI])
    let hrec ← withLocalDeclD `i iTy fun i => do
      withLocalDeclD `x (inFam.beta #[i]) fun x => do
        let bIx := (bodies.beta #[i, x]).consumeMData
        let pI := pFam.beta #[i]
        let pf ← synthNoBufErr bIx pI true (some spec) (some pFam)
        mkLambdaFVars #[i, x] pf
    return ← mkAppOptM ``NoBufErrOn.mutual #[some iTy, some inFam, some outFam, some bodies, some pFam, some hrec, some i0, some x0]
  -- Call to a `Leap.Host.Twin.Body.*` constant
  let fn := e.getAppFn
  if fn.isConst && (`Leap.Host.Twin.Body).isPrefixOf fn.constName! && !isMBody then
    let c := fn.constName!
    let cArgs := e.getAppArgs
    let env ← getEnv
    if let some (rnm, sitesVal) := hasNonBufReadsThm env c then
      let pNonBuf := Expr.lam `s (.const `Leap.Statement.PureSite [])
        (← mkEq (mkApp (.const ``nonBufSite []) (.bvar 0)) (.const ``true [])) .default
      let allPPf ← buildAllPNonBuf sitesVal
      let rwPf := mkAppN (mkApp2 (.const rnm []) pNonBuf allPPf) cArgs
      let basePf ← mkAppM ``NoBufErrOn.of_readsWithin #[rwPf]
      let α := (← inferType e).appArg!
      let weakenFn := Expr.lam `_ α (Expr.lam `_ (mkApp Q (.bvar 0)) (.const ``trivial []) .default) .default
      return ← mkAppOptM ``NoBufErrOn.weaken #[none, some e, none, some Q, some basePf, some weakenFn]
    let lnm := lemmaNameFor c
    if env.contains lnm then
      return mkAppN (.const lnm []) cArgs
    throwError "synthNoBufErr: missing derived lemma for {c}"
  throwError "synthNoBufErr: unsupported expression\n{e}\nfor Q = {Q}"

/-- Derive `NoBufErrOn` for `root` and all its `buf*`-reaching `Twin.Body` callees, naming the root theorem `thmName`. -/
elab "derive_no_buf_err " root:ident " as " thmName:ident : command => do
  let rootNm ← liftCoreM (realizeGlobalConstNoOverload root)
  let env ← getEnv
  let order := collectBufBodies env rootNm
  let ns ← getCurrNamespace
  for fn in order do
    let lnm := if fn == rootNm then ns ++ thmName.getId else lemmaNameFor fn
    if (← getEnv).contains lnm then continue
    let some (.defnInfo d) := (← getEnv).find? fn | throwError "not a def: {fn}"
    let (ty, val) ← liftTermElabM do
      lambdaTelescope d.value fun xs body => do
        let call := mkAppN (.const fn []) xs
        let callTy ← inferType call
        let α := callTy.appArg!
        let (Q, _) ← okPredFor α
        let goal ← mkAppM ``NoBufErrOn #[call, Q]
        let pf ← synthNoBufErr body Q false none none
        let fullTy ← mkForallFVars xs goal
        let fullVal ← mkLambdaFVars xs pf
        return (← instantiateMVars fullTy, ← instantiateMVars fullVal)
    liftCoreM (addDecl (.thmDecl ⟨⟨lnm, [], ty⟩, val, [lnm]⟩))
  logInfo m!"derived NoBufErrOn for {rootNm} ({order.size} bodies)"


/-! ### Buffer-identity tracking (`derive_buf_track`) -/

def isFileBufWriter (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity `alloc.io.buffered.bufwriter.BufWriter 1 &&
    e.appArg!.consumeMData.isConstOf `std.fs.File

def isFileWriterStruct (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity `Kernel.flat.writer.Writer 1 &&
    isFileBufWriter e.appArg!

/-- Canonical `BufWriter`-identity predicate `P : α → Prop` for type `α` with reference `bw0`. -/
partial def bwPredFor (α bw0 : Expr) : MetaM (Expr × Bool) := do
  let α ← whnfD α
  if isFileBufWriter α then
    let eq := mkApp3 (.const ``Eq [1]) α (.bvar 0) bw0
    return (Expr.lam `w α eq .default, true)
  if isFileWriterStruct α then
    let proj := mkApp2 (.const `Kernel.flat.writer.Writer.w [0]) α.appArg! (.bvar 0)
    let eq := mkApp3 (.const ``Eq [1]) α.appArg! proj bw0
    return (Expr.lam `w α eq .default, true)
  if α.isAppOfArity ``Prod 2 then
    let aTy := α.appFn!.appArg!
    let bTy := α.appArg!
    let (pA, hasA) ← bwPredFor aTy bw0
    let (pB, hasB) ← bwPredFor bTy bw0
    if hasA || hasB then
      let fst := mkApp3 (.const ``Prod.fst [0, 0]) aTy bTy (.bvar 0)
      let snd := mkApp3 (.const ``Prod.snd [0, 0]) aTy bTy (.bvar 0)
      let body := mkApp2 (.const ``And []) (pA.beta #[fst]) (pB.beta #[snd])
      return (Expr.lam `p α body .default, true)
  if α.isAppOfArity ``Sum 2 then
    let aTy := α.appFn!.appArg!
    let bTy := α.appArg!
    let (pA, hasA) ← bwPredFor aTy bw0
    let (pB, hasB) ← bwPredFor bTy bw0
    if hasA || hasB then
      let motive := Expr.lam `_ α (.sort .zero) .default
      let body := mkAppN (.const ``Sum.casesOn [1, 0, 0]) #[aTy, bTy, motive, .bvar 0, pA, pB]
      return (Expr.lam `s α body .default, true)
  if α.isAppOfArity `Aeneas.Std.core.result.Result 2 then
    let aTy := α.appFn!.appArg!
    let eTy := α.appArg!
    let (pA, hasA) ← bwPredFor aTy bw0
    if hasA then
      let motive := Expr.lam `_ α (.sort .zero) .default
      let pErr := Expr.lam `_ eTy (.const ``True []) .default
      let body := mkAppN (.const `Aeneas.Std.core.result.Result.casesOn [1, 0, 0]) #[aTy, eTy, motive, .bvar 0, pA, pErr]
      return (Expr.lam `r α body .default, true)
  return (Expr.lam `_ α (.const ``True []) .default, false)

/-- Unpack a hypothesis `hx : (bwPredFor ty bw0).1 term` into atomic `(term, pf)` entries. -/
partial def unpackBwHyp (term ty hx bw0 : Expr) : MetaM (Array (Expr × Expr)) := do
  let ty ← whnfD ty
  if isFileBufWriter ty then
    return #[(term, hx)]
  if isFileWriterStruct ty then
    let proj := mkApp2 (.const `Kernel.flat.writer.Writer.w [0]) ty.appArg! term
    return #[(proj, hx), (term, hx)]
  if ty.isAppOfArity ``Prod 2 then
    let aTy := ty.appFn!.appArg!
    let bTy := ty.appArg!
    let (_, hasA) ← bwPredFor aTy bw0
    let (_, hasB) ← bwPredFor bTy bw0
    if hasA || hasB then
      let fst := mkApp3 (.const ``Prod.fst [0, 0]) aTy bTy term
      let snd := mkApp3 (.const ``Prod.snd [0, 0]) aTy bTy term
      let pfA ← mkAppM ``And.left #[hx]
      let pfB ← mkAppM ``And.right #[hx]
      let mut res := #[(term, hx)]
      if hasA then res := res ++ (← unpackBwHyp fst aTy pfA bw0)
      if hasB then res := res ++ (← unpackBwHyp snd bTy pfB bw0)
      return res
  return #[(term, hx)]

/-- Look up a proof of `target` in `facts` (checking `isDefEq` at reducible transparency). -/
def lookupBwFact (target : Expr) (facts : Array (Expr × Expr)) : MetaM (Option Expr) := do
  for (_, pf) in facts do
    let pfTy ← inferType pf
    if ← withTransparency .reducible (isDefEq pfTy target) then
      return some pf
  return none

/-- Prove `(bwPredFor α bw0).1.beta #[val]` from `facts`. -/
partial def proveBwPred (val α bw0 : Expr) (facts : Array (Expr × Expr)) : MetaM Expr := do
  let α ← whnfD α
  let (pred, nontrivial) ← bwPredFor α bw0
  if !nontrivial then
    return .const ``trivial []
  let target := pred.beta #[val]
  if let some pf ← lookupBwFact target facts then
    return pf
  let v := val.consumeMData
  if isFileBufWriter α then
    let v' ← whnfR v
    if ← withTransparency .reducible (isDefEq v' bw0) then
      return ← mkEqRefl bw0
    let target' ← mkEq v' bw0
    if let some pf ← lookupBwFact target' facts then
      return pf
    throwError "proveBwPred: cannot prove {v'} = {bw0}"
  if isFileWriterStruct α then
    let wField := mkApp2 (.const `Kernel.flat.writer.Writer.w [0]) α.appArg! v
    let wField' ← whnfR wField
    return ← proveBwPred wField' α.appArg! bw0 facts
  if α.isAppOfArity ``Prod 2 then
    let aTy := α.appFn!.appArg!
    let bTy := α.appArg!
    let (v1, v2) :=
      if v.isAppOfArity ``Prod.mk 4 then (v.appFn!.appArg!, v.appArg!)
      else (mkApp3 (.const ``Prod.fst [0, 0]) aTy bTy v, mkApp3 (.const ``Prod.snd [0, 0]) aTy bTy v)
    let pf1 ← proveBwPred v1 aTy bw0 facts
    let pf2 ← proveBwPred v2 bTy bw0 facts
    return ← mkAppM ``And.intro #[pf1, pf2]
  if α.isAppOfArity `Aeneas.Std.core.result.Result 2 then
    let aTy := α.appFn!.appArg!
    if v.isAppOfArity `Aeneas.Std.core.result.Result.Ok 3 then
      return ← proveBwPred v.appArg! aTy bw0 facts
    if v.isAppOfArity `Aeneas.Std.core.result.Result.Err 3 then
      return .const ``trivial []
    throwError "proveBwPred: unsupported Result term {v} for {target}"
  if α.isAppOfArity ``Sum 2 then
    let aTy := α.appFn!.appArg!
    let bTy := α.appArg!
    if v.isAppOfArity ``Sum.inl 3 then
      return ← proveBwPred v.appArg! aTy bw0 facts
    if v.isAppOfArity ``Sum.inr 3 then
      return ← proveBwPred v.appArg! bTy bw0 facts
    throwError "proveBwPred: unsupported Sum term {v} for {target}"
  throwError "proveBwPred: unsupported type {α} for value {v}"

/-- Prove `∀ a, m = ok a → (bwPredFor α bw0).1 a` for lifted `Result α` expressions. -/
partial def proveOkPred (m α bw0 : Expr) (facts : Array (Expr × Expr)) : TermElabM Expr := do
  let (Q, nontrivial) ← bwPredFor α bw0
  if !nontrivial then
    let resTy := mkApp (.const `Aeneas.Std.Result [0]) α
    let eq := mkApp3 (.const ``Eq [1]) resTy m (mkApp2 (.const `Aeneas.Std.Result.ok [0]) α (.bvar 0))
    return Expr.lam `_ α (Expr.lam `_ eq (.const ``trivial []) .default) .default
  let e := m.consumeMData
  if let .letE n ty val body _ := e then
    let (_, hasV) ← bwPredFor ty bw0
    let mut extra : Array (Expr × Expr) := #[]
    if hasV then
      let pfV ← proveBwPred val ty bw0 facts
      extra ← unpackBwHyp val ty pfV bw0
    return ← withLetDecl n ty val fun x => do
      let mut facts' := facts ++ extra
      if hasV then
        let pfX ← proveBwPred x ty bw0 facts'
        facts' := facts' ++ (← unpackBwHyp x ty pfX bw0)
      let pf ← proveOkPred (body.instantiate1 x) α bw0 facts'
      mkLetFVars #[x] pf
  if e.isApp && e.getAppFn.isLambda then
    return ← proveOkPred e.headBeta α bw0 facts
  if let .const c us := e.getAppFn then
    if isMatcherCore (← getEnv) c then
      if let some (.defnInfo d) := (← getEnv).find? c then
        let e' := (d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs
        return ← proveOkPred e' α bw0 facts
  if e.isAppOfArity `Aeneas.Std.Result.ok 2 then
    let v := e.appArg!
    let pfV ← proveBwPred v α bw0 facts
    return mkApp4 (.const ``okPred_ok []) α v Q pfV
  if e.isAppOfArity `Aeneas.Std.Result.fail 2 then
    return mkApp3 (.const ``okPred_fail []) α e.appArg! Q
  if e.isAppOfArity `Aeneas.Std.bind 4 then
    let args := e.getAppArgs
    let xTy := args[0]!
    let mx := args[2]!
    let f := args[3]!
    let (pX, hasX) ← bwPredFor xTy bw0
    if hasX then
      let pfMx ← proveOkPred mx xTy bw0 facts
      let pfF ← withLocalDeclD `x xTy fun x =>
        withLocalDeclD `hx (pX.beta #[x]) fun hx => do
          let facts' := facts ++ (← unpackBwHyp x xTy hx bw0)
          mkLambdaFVars #[x, hx] (← proveOkPred (f.beta #[x]) α bw0 facts')
      return mkAppN (.const ``okPred_aeneas_bind_guard []) #[xTy, α, mx, f, pX, Q, pfMx, pfF]
    let pfF ← withLocalDeclD `x xTy fun x => do
      mkLambdaFVars #[x] (← proveOkPred (f.beta #[x]) α bw0 facts)
    return mkAppN (.const ``okPred_aeneas_bind []) #[xTy, α, mx, f, Q, pfF]
  if e.isAppOfArity ``Bind.bind 6 then
    let args := e.getAppArgs
    let xTy := args[2]!
    let mx := args[4]!
    let f := args[5]!
    let (pX, hasX) ← bwPredFor xTy bw0
    if hasX then
      let pfMx ← proveOkPred mx xTy bw0 facts
      let pfF ← withLocalDeclD `x xTy fun x =>
        withLocalDeclD `hx (pX.beta #[x]) fun hx => do
          let facts' := facts ++ (← unpackBwHyp x xTy hx bw0)
          mkLambdaFVars #[x, hx] (← proveOkPred (f.beta #[x]) α bw0 facts')
      return mkAppN (.const ``okPred_bind_guard []) #[xTy, α, mx, f, pX, Q, pfMx, pfF]
    let pfF ← withLocalDeclD `x xTy fun x => do
      mkLambdaFVars #[x] (← proveOkPred (f.beta #[x]) α bw0 facts)
    return mkAppN (.const ``okPred_bind []) #[xTy, α, mx, f, Q, pfF]
  if e.isAppOfArity ``Prod.casesOn 5 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let bTy := args[1]!
    let scrut := args[3]!
    let f := args[4]!
    let (pA, hasA) ← bwPredFor aTy bw0
    let (pB, hasB) ← bwPredFor bTy bw0
    let pfP ← if hasA || hasB then proveBwPred scrut (mkApp2 (.const ``Prod [0, 0]) aTy bTy) bw0 facts else pure (mkApp4 (.const ``And.intro []) (.const ``True []) (.const ``True []) (.const ``trivial []) (.const ``trivial []))
    let pfF ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `b bTy fun b =>
        withLocalDeclD `ha (pA.beta #[a]) fun ha =>
          withLocalDeclD `hb (pB.beta #[b]) fun hb => do
            let mut facts' := facts
            if hasA then facts' := facts' ++ (← unpackBwHyp a aTy ha bw0)
            if hasB then facts' := facts' ++ (← unpackBwHyp b bTy hb bw0)
            mkLambdaFVars #[a, b, ha, hb] (← proveOkPred (f.beta #[a, b]) α bw0 facts')
    return mkAppN (.const ``okPred_prod_cases []) #[aTy, bTy, α, scrut, f, pA, pB, Q, pfP, pfF]
  if e.isAppOfArity `Aeneas.Std.core.result.Result.casesOn 6 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let eTy := args[1]!
    let scrut := args[3]!
    let fOk := args[4]!
    let fErr := args[5]!
    let (pA, hasA) ← bwPredFor aTy bw0
    let pfR ← if hasA then proveBwPred scrut (mkApp2 (.const `Aeneas.Std.core.result.Result [0, 0]) aTy eTy) bw0 facts else pure (mkApp3 (.const ``resTrue []) aTy eTy scrut)
    let pfOk ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (pA.beta #[a]) fun ha => do
        let mut facts' := facts
        if hasA then facts' := facts' ++ (← unpackBwHyp a aTy ha bw0)
        mkLambdaFVars #[a, ha] (← proveOkPred (fOk.beta #[a]) α bw0 facts')
    let pfErr ← withLocalDeclD `e eTy fun ev => do
      mkLambdaFVars #[ev] (← proveOkPred (fErr.beta #[ev]) α bw0 facts)
    return mkAppN (.const ``okPred_result_cases []) #[aTy, eTy, α, scrut, fOk, fErr, pA, Q, pfR, pfOk, pfErr]
  if e.isAppOfArity ``dite 5 then
    let args := e.getAppArgs
    let prop := args[1]!
    let tBr := args[3]!
    let eBr := args[4]!
    let pfT ← withLocalDeclD `h prop fun h => do mkLambdaFVars #[h] (← proveOkPred (tBr.beta #[h]) α bw0 facts)
    let pfE ← withLocalDeclD `h (mkNot prop) fun h => do mkLambdaFVars #[h] (← proveOkPred (eBr.beta #[h]) α bw0 facts)
    return mkAppN (.const ``okPred_dite []) #[α, prop, args[2]!, tBr, eBr, Q, pfT, pfE]
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let prop := args[1]!
    let tBr := args[3]!
    let eBr := args[4]!
    let pfT ← withLocalDeclD `h prop fun h => do mkLambdaFVars #[h] (← proveOkPred tBr α bw0 facts)
    let pfE ← withLocalDeclD `h (mkNot prop) fun h => do mkLambdaFVars #[h] (← proveOkPred eBr α bw0 facts)
    return mkAppN (.const ``okPred_ite []) #[α, prop, args[2]!, tBr, eBr, Q, pfT, pfE]
  if e.isAppOfArity ``Bool.casesOn 4 then
    let args := e.getAppArgs
    let pfF ← proveOkPred args[2]! α bw0 facts
    let pfT ← proveOkPred args[3]! α bw0 facts
    return mkAppN (.const ``okPred_bool_cases []) #[α, args[1]!, args[2]!, args[3]!, Q, pfF, pfT]
  if e.isAppOfArity ``Option.casesOn 5 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let pfN ← proveOkPred args[3]! α bw0 facts
    let pfS ← withLocalDeclD `a aTy fun a => do mkLambdaFVars #[a] (← proveOkPred (args[4]!.beta #[a]) α bw0 facts)
    return mkAppN (.const ``okPred_option_cases []) #[aTy, α, args[2]!, args[3]!, args[4]!, Q, pfN, pfS]
  if e.isAppOfArity ``Sum.casesOn 6 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let bTy := args[1]!
    let scrut := args[3]!
    let fInl := args[4]!
    let fInr := args[5]!
    let (pA, hasA) ← bwPredFor aTy bw0
    let (pB, hasB) ← bwPredFor bTy bw0
    let pfS ← if hasA || hasB then proveBwPred scrut (mkApp2 (.const ``Sum [0, 0]) aTy bTy) bw0 facts
      else pure (mkApp3 (.const ``sumTrue []) aTy bTy scrut)
    let pfInl ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (pA.beta #[a]) fun ha => do
        let mut facts' := facts
        if hasA then facts' := facts' ++ (← unpackBwHyp a aTy ha bw0)
        mkLambdaFVars #[a, ha] (← proveOkPred (fInl.beta #[a]) α bw0 facts')
    let pfInr ← withLocalDeclD `b bTy fun b =>
      withLocalDeclD `hb (pB.beta #[b]) fun hb => do
        let mut facts' := facts
        if hasB then facts' := facts' ++ (← unpackBwHyp b bTy hb bw0)
        mkLambdaFVars #[b, hb] (← proveOkPred (fInr.beta #[b]) α bw0 facts')
    return mkAppN (.const ``okPred_sum_cases []) #[aTy, bTy, α, scrut, fInl, fInr, pA, pB, Q, pfS, pfInl, pfInr]
  if e.isAppOfArity `Aeneas.Std.uncurry 5 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let bTy := args[1]!
    let f := args[3]!
    let scrut := args[4]!
    let (pA, hasA) ← bwPredFor aTy bw0
    let (pB, hasB) ← bwPredFor bTy bw0
    let pfP ← if hasA || hasB then proveBwPred scrut (mkApp2 (.const ``Prod [0, 0]) aTy bTy) bw0 facts else pure (mkApp4 (.const ``And.intro []) (.const ``True []) (.const ``True []) (.const ``trivial []) (.const ``trivial []))
    let pfF ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `b bTy fun b =>
        withLocalDeclD `ha (pA.beta #[a]) fun ha =>
          withLocalDeclD `hb (pB.beta #[b]) fun hb => do
            let mut facts' := facts
            if hasA then facts' := facts' ++ (← unpackBwHyp a aTy ha bw0)
            if hasB then facts' := facts' ++ (← unpackBwHyp b bTy hb bw0)
            mkLambdaFVars #[a, b, ha, hb] (← proveOkPred (f.beta #[a, b]) α bw0 facts')
    return mkAppN (.const ``okPred_uncurry []) #[aTy, bTy, α, f, scrut, pA, pB, Q, pfP, pfF]
  throwError "proveOkPred: unsupported lifted expression (fn={e.getAppFn}, arity={e.getAppNumArgs})\n{e}\nfor type {α}"

def btLemmaNameFor (fn : Name) : Name :=
  `_private.Leap.Host.NoBufErr ++ fn ++ `bufTrack

/-- Synthesize a proof of `BufTrackOn bw0 e Q` (or `MBufTrackOn bw0 pinFam poutFam e Q`). -/
partial def synthBufTrack (e α Q bw0 : Expr) (isMBody : Bool)
    (pinFamOpt poutFamOpt : Option Expr) (facts : Array (Expr × Expr)) : TermElabM Expr := do
  let e := e.consumeMData
  if let .letE n ty val body _ := e then
    let (_, hasV) ← bwPredFor ty bw0
    let mut extra : Array (Expr × Expr) := #[]
    if hasV then
      let pfV ← proveBwPred val ty bw0 facts
      extra ← unpackBwHyp val ty pfV bw0
    return ← withLetDecl n ty val fun x => do
      let mut facts' := facts ++ extra
      if hasV then
        let pfX ← proveBwPred x ty bw0 facts'
        facts' := facts' ++ (← unpackBwHyp x ty pfX bw0)
      let pf ← synthBufTrack (body.instantiate1 x) α Q bw0 isMBody pinFamOpt poutFamOpt facts'
      mkLetFVars #[x] pf
  if e.isApp && e.getAppFn.isLambda then
    return ← synthBufTrack e.headBeta α Q bw0 isMBody pinFamOpt poutFamOpt facts
  if let .const c us := e.getAppFn then
    if isMatcherCore (← getEnv) c then
      if let some (.defnInfo d) := (← getEnv).find? c then
        let e' := (d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs
        return ← synthBufTrack e' α Q bw0 isMBody pinFamOpt poutFamOpt facts
  -- Body.lift / MBody.lift
  if !isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.lift 3 then
    let m := e.appArg!
    let (_, nontrivial) ← bwPredFor α bw0
    if !nontrivial then
      return ← mkAppOptM ``BufTrackOn.lift_true #[some α, some bw0, some m]
    let hm ← proveOkPred m α bw0 facts
    return mkAppN (.const ``BufTrackOn.lift []) #[α, bw0, m, Q, hm]
  if isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.lift 6 then
    let m := e.appArg!
    let (_, nontrivial) ← bwPredFor α bw0
    if !nontrivial then
      return ← mkAppOptM ``MBufTrackOn.lift_true #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some α, some m]
    let hm ← proveOkPred m α bw0 facts
    return mkAppN (.const ``MBufTrackOn.lift []) #[e.getAppArgs[1]!, e.getAppArgs[2]!, e.getAppArgs[3]!, bw0, pinFamOpt.get!, poutFamOpt.get!, α, m, Q, hm]
  -- Body.read
  if !isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.read 3 then
    let args := e.getAppArgs
    let site := args[1]!
    let arg := args[2]!
    let siteNm := site.getAppFn.constName!
    let bwTy := .const ``FileBufWriter []
    if siteNm == `Leap.Statement.PureSite.bufWriteAll then
      let argTy ← whnfD (← inferType arg)
      let fst := mkApp3 (.const ``Prod.fst [0, 0]) argTy.appFn!.appArg! argTy.appArg! arg
      let ha ← proveBwPred fst bwTy bw0 facts
      return ← mkAppOptM ``BufTrackOn.read_bufWriteAll #[some bw0, some arg, some ha]
    else if siteNm == `Leap.Statement.PureSite.bufSeek then
      let argTy ← whnfD (← inferType arg)
      let fst := mkApp3 (.const ``Prod.fst [0, 0]) argTy.appFn!.appArg! argTy.appArg! arg
      let ha ← proveBwPred fst bwTy bw0 facts
      return ← mkAppOptM ``BufTrackOn.read_bufSeek #[some bw0, some arg, some ha]
    else if siteNm == `Leap.Statement.PureSite.bufFlush then
      let ha ← proveBwPred arg bwTy bw0 facts
      return ← mkAppOptM ``BufTrackOn.read_bufFlush #[some bw0, some arg, some ha]
    else if siteNm == `Leap.Statement.PureSite.bufStreamPosition then
      let ha ← proveBwPred arg bwTy bw0 facts
      return ← mkAppOptM ``BufTrackOn.read_bufStreamPosition #[some bw0, some arg, some ha]
    else
      return ← mkAppOptM ``BufTrackOn.read_nonBuf #[some bw0, some site, some arg, some (← mkEqRefl (.const ``true []))]
  -- MBody.ofBody
  if isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.ofBody 6 then
    let b := e.appArg!
    let pf ← synthBufTrack b α Q bw0 false none none facts
    return ← mkAppOptM ``MBufTrackOn.ofBody #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some α, some b, some Q, some pf]
  -- MBody.call
  if isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.call 6 then
    let args := e.getAppArgs
    let inFam := args[2]!
    let j := args[4]!
    let x := args[5]!
    let inTy ← whnfD (inFam.beta #[j])
    let hx ← proveBwPred x inTy bw0 facts
    return ← mkAppOptM ``MBufTrackOn.call #[some args[1]!, some inFam, some args[3]!, some bw0, pinFamOpt, poutFamOpt, some j, some x, some hx]
  -- Body.bind / MBody.bind
  if (!isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.bind 5) ||
     (isMBody && e.isAppOfArity `Leap.Host.Occurrence.MBody.bind 8) then
    let args := e.getAppArgs
    let (aTy, b, g) := if isMBody then (args[4]!, args[6]!, args[7]!) else (args[1]!, args[3]!, args[4]!)
    let (pPred, nontrivial) ← bwPredFor aTy bw0
    let pfB ← synthBufTrack b aTy pPred bw0 isMBody pinFamOpt poutFamOpt facts
    let pfG ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (pPred.beta #[a]) fun ha => do
        let mut facts' := facts
        if nontrivial then
          facts' := facts' ++ (← unpackBwHyp a aTy ha bw0)
        mkLambdaFVars #[a, ha] (← synthBufTrack (g.beta #[a]) α Q bw0 isMBody pinFamOpt poutFamOpt facts')
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.bind #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some aTy, some α, some b, some g, some pPred, some Q, some pfB, some pfG]
    else
      return ← mkAppOptM ``BufTrackOn.bind #[some aTy, some α, some bw0, some b, some g, some pPred, some Q, some pfB, some pfG]
  -- dite
  if e.isAppOfArity ``dite 5 then
    let args := e.getAppArgs
    let prop := args[1]!
    let tBr := args[3]!
    let eBr := args[4]!
    let pfT ← withLocalDeclD `h prop fun h => do mkLambdaFVars #[h] (← synthBufTrack (tBr.beta #[h]) α Q bw0 isMBody pinFamOpt poutFamOpt facts)
    let pfE ← withLocalDeclD `h (mkNot prop) fun h => do mkLambdaFVars #[h] (← synthBufTrack (eBr.beta #[h]) α Q bw0 isMBody pinFamOpt poutFamOpt facts)
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.dite #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some α, some prop, some args[2]!, some tBr, some eBr, some Q, some pfT, some pfE]
    else
      return ← mkAppOptM ``BufTrackOn.dite #[some α, some bw0, some prop, some args[2]!, some tBr, some eBr, some Q, some pfT, some pfE]
  -- ite
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let prop := args[1]!
    let tBr := args[3]!
    let eBr := args[4]!
    let pfT ← withLocalDeclD `h prop fun h => do mkLambdaFVars #[h] (← synthBufTrack tBr α Q bw0 isMBody pinFamOpt poutFamOpt facts)
    let pfE ← withLocalDeclD `h (mkNot prop) fun h => do mkLambdaFVars #[h] (← synthBufTrack eBr α Q bw0 isMBody pinFamOpt poutFamOpt facts)
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.ite #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some α, some prop, some args[2]!, some tBr, some eBr, some Q, some pfT, some pfE]
    else
      return ← mkAppOptM ``BufTrackOn.ite #[some α, some bw0, some prop, some args[2]!, some tBr, some eBr, some Q, some pfT, some pfE]
  -- Bool.casesOn
  if e.isAppOfArity ``Bool.casesOn 4 then
    let args := e.getAppArgs
    let pfF ← synthBufTrack args[2]! α Q bw0 isMBody pinFamOpt poutFamOpt facts
    let pfT ← synthBufTrack args[3]! α Q bw0 isMBody pinFamOpt poutFamOpt facts
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.bool_cases #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some α, some args[1]!, some args[2]!, some args[3]!, some Q, some pfF, some pfT]
    else
      return ← mkAppOptM ``BufTrackOn.bool_cases #[some α, some bw0, some args[1]!, some args[2]!, some args[3]!, some Q, some pfF, some pfT]
  -- Ordering.casesOn
  if e.isAppOfArity ``Ordering.casesOn 5 then
    let args := e.getAppArgs
    let pfLt ← synthBufTrack args[2]! α Q bw0 isMBody pinFamOpt poutFamOpt facts
    let pfEq ← synthBufTrack args[3]! α Q bw0 isMBody pinFamOpt poutFamOpt facts
    let pfGt ← synthBufTrack args[4]! α Q bw0 isMBody pinFamOpt poutFamOpt facts
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.ordering_cases #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some α, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some Q, some pfLt, some pfEq, some pfGt]
    else
      return ← mkAppOptM ``BufTrackOn.ordering_cases #[some α, some bw0, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some Q, some pfLt, some pfEq, some pfGt]
  -- Option.casesOn
  if e.isAppOfArity ``Option.casesOn 5 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let pfN ← synthBufTrack args[3]! α Q bw0 isMBody pinFamOpt poutFamOpt facts
    let pfS ← withLocalDeclD `a aTy fun a => do mkLambdaFVars #[a] (← synthBufTrack (args[4]!.beta #[a]) α Q bw0 isMBody pinFamOpt poutFamOpt facts)
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.option_cases #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some aTy, some α, some args[2]!, some args[3]!, some args[4]!, some Q, some pfN, some pfS]
    else
      return ← mkAppOptM ``BufTrackOn.option_cases #[some aTy, some α, some bw0, some args[2]!, some args[3]!, some args[4]!, some Q, some pfN, some pfS]
  -- Prod.casesOn
  if e.isAppOfArity ``Prod.casesOn 5 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let bTy := args[1]!
    let scrut := args[3]!
    let f := args[4]!
    let (pA, hasA) ← bwPredFor aTy bw0
    let (pB, hasB) ← bwPredFor bTy bw0
    let pfP ← if hasA || hasB then proveBwPred scrut (mkApp2 (.const ``Prod [0, 0]) aTy bTy) bw0 facts else pure (mkApp4 (.const ``And.intro []) (.const ``True []) (.const ``True []) (.const ``trivial []) (.const ``trivial []))
    let pfF ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `b bTy fun b =>
        withLocalDeclD `ha (pA.beta #[a]) fun ha =>
          withLocalDeclD `hb (pB.beta #[b]) fun hb => do
            let mut facts' := facts
            if hasA then facts' := facts' ++ (← unpackBwHyp a aTy ha bw0)
            if hasB then facts' := facts' ++ (← unpackBwHyp b bTy hb bw0)
            mkLambdaFVars #[a, b, ha, hb] (← synthBufTrack (f.beta #[a, b]) α Q bw0 isMBody pinFamOpt poutFamOpt facts')
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.prod_cases #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some aTy, some bTy, some α, some scrut, some f, some pA, some pB, some Q, some pfP, some pfF]
    else
      return ← mkAppOptM ``BufTrackOn.prod_cases #[some aTy, some bTy, some α, some bw0, some scrut, some f, some pA, some pB, some Q, some pfP, some pfF]
  -- core.result.Result.casesOn
  if e.isAppOfArity `Aeneas.Std.core.result.Result.casesOn 6 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let eTy := args[1]!
    let scrut := args[3]!
    let fOk := args[4]!
    let fErr := args[5]!
    let (pA, hasA) ← bwPredFor aTy bw0
    let pfR ← if hasA then proveBwPred scrut (mkApp2 (.const `Aeneas.Std.core.result.Result [0, 0]) aTy eTy) bw0 facts else pure (mkApp3 (.const ``resTrue []) aTy eTy scrut)
    let pfOk ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (pA.beta #[a]) fun ha => do
        let mut facts' := facts
        if hasA then facts' := facts' ++ (← unpackBwHyp a aTy ha bw0)
        mkLambdaFVars #[a, ha] (← synthBufTrack (fOk.beta #[a]) α Q bw0 isMBody pinFamOpt poutFamOpt facts')
    let pfErr ← withLocalDeclD `e eTy fun ev => do
      mkLambdaFVars #[ev] (← synthBufTrack (fErr.beta #[ev]) α Q bw0 isMBody pinFamOpt poutFamOpt facts)
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.result_cases #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some aTy, some eTy, some α, some scrut, some fOk, some fErr, some pA, some Q, some pfR, some pfOk, some pfErr]
    else
      return ← mkAppOptM ``BufTrackOn.result_cases #[some aTy, some eTy, some α, some bw0, some scrut, some fOk, some fErr, some pA, some Q, some pfR, some pfOk, some pfErr]
  -- Sum.casesOn
  if e.isAppOfArity ``Sum.casesOn 6 then
    let args := e.getAppArgs
    let aTy := args[0]!
    let bTy := args[1]!
    let scrut := args[3]!
    let fInl := args[4]!
    let fInr := args[5]!
    let (pA, hasA) ← bwPredFor aTy bw0
    let (pB, hasB) ← bwPredFor bTy bw0
    let pfS ← if hasA || hasB then proveBwPred scrut (mkApp2 (.const ``Sum [0, 0]) aTy bTy) bw0 facts else pure (mkApp3 (.const ``sumTrue []) aTy bTy scrut)
    let pfInl ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (pA.beta #[a]) fun ha => do
        let mut facts' := facts
        if hasA then facts' := facts' ++ (← unpackBwHyp a aTy ha bw0)
        mkLambdaFVars #[a, ha] (← synthBufTrack (fInl.beta #[a]) α Q bw0 isMBody pinFamOpt poutFamOpt facts')
    let pfInr ← withLocalDeclD `b bTy fun b =>
      withLocalDeclD `hb (pB.beta #[b]) fun hb => do
        let mut facts' := facts
        if hasB then facts' := facts' ++ (← unpackBwHyp b bTy hb bw0)
        mkLambdaFVars #[b, hb] (← synthBufTrack (fInr.beta #[b]) α Q bw0 isMBody pinFamOpt poutFamOpt facts')
    if isMBody then
      return ← mkAppOptM ``MBufTrackOn.sum_cases #[none, none, none, some bw0, pinFamOpt, poutFamOpt, some aTy, some bTy, some α, some scrut, some fInl, some fInr, some pA, some pB, some Q, some pfS, some pfInl, some pfInr]
    else
      return ← mkAppOptM ``BufTrackOn.sum_cases #[some aTy, some bTy, some α, some bw0, some scrut, some fInl, some fInr, some pA, some pB, some Q, some pfS, some pfInl, some pfInr]
  -- Body.mutual
  if !isMBody && e.isAppOfArity `Leap.Host.Occurrence.Body.mutual 7 then
    let args := e.getAppArgs
    let iTy := args[1]!
    let inFam := args[2]!
    let outFam := args[3]!
    let bodies := args[4]!
    let i0 := args[5]!
    let x0 := args[6]!
    let pinFam ← withLocalDeclD `i iTy fun i => do
      let inI ← whnfD (inFam.beta #[i])
      let (pI, _) ← bwPredFor inI bw0
      mkLambdaFVars #[i] pI
    let poutFam ← withLocalDeclD `i iTy fun i => do
      let outI ← whnfD (outFam.beta #[i])
      let (pI, _) ← bwPredFor outI bw0
      mkLambdaFVars #[i] pI
    let hrec ← withLocalDeclD `i iTy fun i => do
      let inI ← whnfD (inFam.beta #[i])
      let outI ← whnfD (outFam.beta #[i])
      let pInI := pinFam.beta #[i]
      let pOutI := poutFam.beta #[i]
      withLocalDeclD `x inI fun x =>
        withLocalDeclD `hx (pInI.beta #[x]) fun hx => do
          let facts' := facts ++ (← unpackBwHyp x inI hx bw0)
          let bIx := (bodies.beta #[i, x]).consumeMData
          let pf ← synthBufTrack bIx outI pOutI bw0 true (some pinFam) (some poutFam) facts'
          mkLambdaFVars #[i, x, hx] pf
    let in0 ← whnfD (inFam.beta #[i0])
    let hx0 ← proveBwPred x0 in0 bw0 facts
    return ← mkAppOptM ``BufTrackOn.mutual #[some iTy, some inFam, some outFam, some bw0, some bodies, some pinFam, some poutFam, some hrec, some i0, some x0, some hx0]
  -- Call to a `Leap.Host.Twin.Body.*` constant
  let fn := e.getAppFn
  if fn.isConst && (`Leap.Host.Twin.Body).isPrefixOf fn.constName! && !isMBody then
    let c := fn.constName!
    let cArgs := e.getAppArgs
    let env ← getEnv
    if let some (rnm, sitesVal) := hasNonBufReadsThm env c then
      let pNonBuf := Expr.lam `s (.const `Leap.Statement.PureSite [])
        (← mkEq (mkApp (.const ``nonBufSite []) (.bvar 0)) (.const ``true [])) .default
      let allPPf ← buildAllPNonBuf sitesVal
      let rwPf := mkAppN (mkApp2 (.const rnm []) pNonBuf allPPf) cArgs
      return ← mkAppOptM ``BufTrackOn.of_readsWithin #[some α, some bw0, some e, some rwPf]
    let lnm := btLemmaNameFor c
    if env.contains lnm then
      let mut appArgs := cArgs.push bw0
      for a in cArgs do
        let aTy ← inferType a
        let (_, hasA) ← bwPredFor aTy bw0
        if hasA then
          let pfA ← proveBwPred a aTy bw0 facts
          appArgs := appArgs.push pfA
      return mkAppN (.const lnm []) appArgs
    throwError "synthBufTrack: missing derived lemma for {c}"
  throwError "synthBufTrack: unsupported expression
{e}
for α = {α}"

/-- Derive `BufTrackOn` for all `buf*`-reaching `Twin.Body` callees of `root` (excluding `root` itself,
which creates the buffer via `bufNew`). -/
elab "derive_buf_track " root:ident : command => do
  let rootNm ← liftCoreM (realizeGlobalConstNoOverload root)
  let env ← getEnv
  let order := collectBufBodies env rootNm
  let mut count := 0
  for fn in order do
    if fn == rootNm then continue
    let lnm := btLemmaNameFor fn
    if (← getEnv).contains lnm then continue
    let some (.defnInfo d) := (← getEnv).find? fn | throwError "not a def: {fn}"
    let (ty, val) ← liftTermElabM do
      lambdaTelescope d.value fun xs body => do
        let bwTy := .const ``FileBufWriter []
        withLocalDeclD `bw0 bwTy fun bw0 => do
          let rec bindHyps (i : Nat) (hyps : Array Expr) (facts : Array (Expr × Expr)) :
              TermElabM (Expr × Expr) := do
            if h : i < xs.size then
              let x := xs[i]
              let xTy ← inferType x
              let (pX, hasX) ← bwPredFor xTy bw0
              if hasX then
                withLocalDeclD `hx (pX.beta #[x]) fun hx => do
                  let facts' := facts ++ (← unpackBwHyp x xTy hx bw0)
                  bindHyps (i + 1) (hyps.push hx) facts'
              else
                bindHyps (i + 1) hyps facts
            else
              let call := mkAppN (.const fn []) xs
              let callTy ← inferType call
              let α := callTy.appArg!
              let (Q, _) ← bwPredFor α bw0
              let goal ← mkAppM ``BufTrackOn #[bw0, call, Q]
              let pf ← synthBufTrack body α Q bw0 false none none facts
              let allVars := (xs.push bw0) ++ hyps
              let fullTy ← mkForallFVars allVars goal
              let fullVal ← mkLambdaFVars allVars pf
              return (← instantiateMVars fullTy, ← instantiateMVars fullVal)
          bindHyps 0 #[] #[]
    liftCoreM (addDecl (.thmDecl ⟨⟨lnm, [], ty⟩, val, [lnm]⟩))
    count := count + 1
  logInfo m!"derived BufTrackOn for callees of {rootNm} ({count} bodies)"

/-- Apply the derived `BufTrackOn` lemma to an `eval` hypothesis `h : (callee ... bw).eval ... q = ok (v, rest)`
given `hq : AllReplies sameBwReply q`, without naming `callee`'s monomorphization hash. -/
elab "buf_track_eval " h:term ", " hq:term : term => do
  let hExpr ← elabTerm h none
  let hqExpr ← elabTerm hq none
  let hTy ← whnfR (← inferType hExpr)
  -- hTy is `(Body.eval b b.entry q) = ok (v, rest)`
  let some (_, lhs, _) := hTy.eq? | throwError "buf_track_eval: expected equality, got {hTy}"
  let b := lhs.getAppArgs[2]!
  let fn := b.getAppFn
  let some c := fn.constName? | throwError "buf_track_eval: body head is not a constant: {b}"
  let lnm := btLemmaNameFor c
  unless (← getEnv).contains lnm do
    throwError "buf_track_eval: no derived BufTrackOn lemma for {c}"
  let cArgs := b.getAppArgs
  -- Find the FileBufWriter argument to use as bw0
  let mut bw0Opt : Option Expr := none
  for a in cArgs do
    let aTy ← whnfD (← inferType a)
    if isFileBufWriter aTy then
      bw0Opt := some a
  let some bw0 := bw0Opt | throwError "buf_track_eval: no FileBufWriter argument in {b}"
  let mut appArgs := cArgs.push bw0
  for a in cArgs do
    let aTy ← inferType a
    let (_, hasA) ← bwPredFor aTy bw0
    if hasA then
      appArgs := appArgs.push (← mkEqRefl bw0)
  let btPf := mkAppN (.const lnm []) appArgs
  return mkAppN btPf #[lhs.getAppArgs[4]!, (hTy.eq?.get!.2.2.appArg!).getAppArgs[2]!, (hTy.eq?.get!.2.2.appArg!).getAppArgs[3]!, hExpr, hqExpr]

end Leap.Host.NoBufErr
