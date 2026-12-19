module

public import LeapRefinement.Host.BodyComposition
public meta import Lean
public meta import LeapRefinement.Fixpoint

/-!
# One read per site occurrence

`Recovers` certifies a core only at the devices' answers, so it cannot see whether every dynamic site call of the
source has a read of its own: inside Lean, two calls of a device at equal arguments are one value. That property is
in the shape of the recovery proofs instead.

Each check is of one host instance `I` (`Generated`, the fine host, or `Pure`): its cores `Leap.Host.I.Body.*`, its
rules `Leap.Host.I.Rule.*` from the module `LeapRefinement.Host.I.Rules`, and its recovery modules
`LeapRefinement.Host.I.Recovers.*`. A check runs only in a module of its instance and fails when it checks nothing.

* `check_host_reads I` walks every recovery the current module declares. A recovery must be a tree of the
  combinators `lift`, `bind`, `dite`, `fix`, `ofBody`, `call`, the instance's rules (a core reads a site only through
  its rule), the recoveries of the instance's other cores, and
  `casesOn` with such trees as cases; `of_eq` may rewrite only with `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right`, `if_pos`, `if_neg`, `dif_pos`, `dif_neg`,
  `eqRec_const`, `eqRec_const_apply` (dropping a cast whose motive ignores its index), `(bind_ok v k).symm` and the
  unfolding equation of the recovery's own source function. Any other term where a
  combinator is expected is an error.
* `check_host_rules I within emb` checks that every rule is one `read` of the site it is named for, in a site family
  `I`'s embedding `emb` covers whole.
* `check_site_heads I` checks that every site a rule reads has a `sourceCall` that, unfolded with the kernel's full
  transparency, is an application of an axiom or opaque constant or projection 0 of one (a sealed stand-in), `fail`
  or `div` (a source with no reply to recover), or a `bind` whose first action is one of these. The one exception is
  `onceLockGetMutBack`, whose source is the pure application `back v` of the function an `onceLockGetMut` reply hands
  out; `check_host_reads` confines that function in every core to the arguments of `onceLockGetMutBack` reads, so a
  core cannot apply it without the read. It also fails when two site instances have the same reduced argument and
  reply types: such sites would be one site under two labels.

None of these combinators can merge or drop a site call: `read` takes one occurrence, `bind`'s continuation has no
hypothesis about its reply, `lift` absorbs only terms the refusal gate proves device-free, and a stand-in is never
definitionally a term without its own application, since the kernel cannot unfold it. Merging two calls takes an
equation between source terms, which the `of_eq` whitelist refuses.
-/

public meta section

open Lean Meta Elab Command
open Leap.Host.Occurrence

namespace Leap.Host.ReadCheck

def bodyNs (inst : Name) : Name := `Leap.Host ++ inst ++ `Body
def ruleNs (inst : Name) : Name := `Leap.Host ++ inst ++ `Rule
def recoversModules (inst : Name) : Name := `LeapRefinement.Host ++ inst ++ `Recovers
def rulesModule (inst : Name) : Name := `LeapRefinement.Host ++ inst ++ `Rules

/-- `e` without its leading binders, which stay loose, and without the type ascriptions (`@id T e`) a definitional
change leaves: the walk reads heads only. -/
partial def stripLams (e : Expr) : Expr :=
  match e.headBeta with
  | .lam _ _ b _ => stripLams b
  | .mdata _ x => stripLams x
  | e => if e.isAppOfArity ``id 2 then stripLams e.appArg! else e

/-- The argument of the full application `e` at the binder named `n` of its head constant. -/
def argNamed (e : Expr) (n : Name) : MetaM Expr := do
  let c := e.getAppFn.constName!
  -- The binders as written in the constant's type: no reduction, so the walk stays linear in the term.
  let rec binders : Expr → Array Name → Array Name
    | .forallE x _ b _, acc => binders b (acc.push x)
    | _, acc => acc
  let names := binders (← getConstInfo c).type #[]
  unless e.getAppNumArgs == names.size do throwError "{c} is not fully applied in {e}"
  let some i := names.findIdx? (· == n) | throwError "{c} has no binder {n}"
  return e.getAppArgs[i]!

/-- Fail unless the current module is one of the host instance `inst`'s modules of `kind` (`Bodies`, `Recovers` or
`Rules`): a check of one instance never runs over another's declarations. -/
def requireModule (inst kind : Name) : MetaM Unit := do
  let m := (← getEnv).mainModule
  unless (`LeapRefinement.Host ++ inst ++ kind).isPrefixOf m do
    throwError "this command checks the {kind} of {inst}, but runs in {m}"

/-- Whether `c` is a recovery of the host instance `inst` declared by one of its recovery modules: this one, or an
imported one. -/
def isRecovery (inst c : Name) : MetaM Bool := do
  unless (bodyNs inst).isPrefixOf c && c.getString! == "recovers" do return false
  let env ← getEnv
  match env.getModuleIdxFor? c with
  | none => return (recoversModules inst).isPrefixOf env.mainModule
  | some idx => return (recoversModules inst).isPrefixOf env.allImportedModuleNames[idx.toNat]!

/-- `e` with its leading binders opened as fresh variables (`hyp` marks the first as a branch hypothesis) and without
the type ascriptions (`@id T e`) a definitional change leaves. The walk reads heads only, so the variables need no
types. -/
partial def enter (hyps : FVarIdSet) (e : Expr) (hyp : Bool) : MetaM (FVarIdSet × Expr) := do
  match e.headBeta with
  | .lam _ _ b _ =>
    let x ← mkFreshFVarId
    enter (if hyp then hyps.insert x else hyps) (b.instantiate1 (.fvar x)) false
  | .mdata _ x => enter hyps x hyp
  -- A case split binds its cases' bodies once (`B`); the walk reads the term with them in place.
  | .letE _ _ v b _ => enter hyps (b.instantiate1 v) hyp
  | e =>
    if hyp then throwError "a branch that binds no hypothesis: {e}"
    if e.isAppOfArity ``id 2 then enter hyps e.appArg! false else return (hyps, e)

/-- An equation `of_eq` may rewrite with. A conditional's equation takes the hypothesis of the branch it sits in: a
proof built from anything else (a stand-in's equation) could carry an equation between source terms into the
rewrite. -/
def checkEquation (getOwnEqn : MetaM (Option Name)) (hyps : FVarIdSet) (h : Expr) : MetaM Unit := do
  let h := h.headBeta
  let some c := h.getAppFn.constName? | throwError "of_eq with a non-constant equation {h}"
  for (cond, hyp) in [(``if_pos, `hc), (``if_neg, `hnc), (``dif_pos, `hc), (``dif_neg, `hnc)] do
    if c == cond then
      match ← argNamed h hyp with
      | .fvar x => if hyps.contains x then return
      | _ => pure ()
      throwError "of_eq with {c} at a hypothesis that is not the branch's: {h}"
  if [``ite_eq_left, ``ite_eq_right, ``dite_eq_left, ``dite_eq_right].contains c && h.getAppNumArgs == 6 then
    match h.getArg! 2 with
    | .fvar x => if hyps.contains x then return
    | _ => pure ()
    throwError "of_eq with {c} at a hypothesis that is not the branch's: {h}"
  if [``Leap.Host.Occurrence.eqRec_const, ``Leap.Host.Occurrence.eqRec_const_apply].contains c then
    return
  if c == ``Eq.symm && h.appArg!.headBeta.isAppOf ``Aeneas.Std.bind_ok then return
  if (← getOwnEqn) == some c then return
  throwError "of_eq with the equation {c}, which is not a conditional's, `bind_ok`'s or the source's unfolding"

/-- A case split a recovery may take: the `casesOn` of an inductive type with no indices that is never a
proposition, so that it matches on data and binds no proof of an equation between source terms. -/
def checkCaseSplit (c : Name) : MetaM InductiveVal := do
  let .inductInfo ind ← getConstInfo c.getPrefix | throwError "{c} is no inductive's casesOn"
  unless ind.numIndices == 0 do throwError "a case split on the indexed family {ind.name}"
  let isData ← forallTelescope ind.type fun _ s => return match s with
    | .sort l => l.isNeverZero
    | _ => false
  unless isData do throwError "a case split on {ind.name}, which can be a proposition"
  return ind

mutual

/-- Walk a term where a `BodyImplementation` or `MBodyImpl` (possibly under binders) is expected. -/
partial def walk (inst : Name) (getOwnEqn : MetaM (Option Name)) (hyps : FVarIdSet) (e : Expr) : MetaM Unit := do
  let (hyps, e) ← enter hyps e false
  let some c := e.getAppFn.constName? | throwError "expected a host combinator, got {e}"
  if (ruleNs inst).isPrefixOf c then
    let env ← getEnv
    let declared := (env.getModuleIdxFor? c).map (env.allImportedModuleNames[·.toNat]!) |>.getD env.mainModule
    unless declared == rulesModule inst do
      throwError "the rule {c} is declared in {declared}, not in {rulesModule inst}"
    return
  if [``BodyImplementation.lift, ``MBodyImpl.lift, ``MBodyImpl.call].contains c then
    let _ ← argNamed e (if c == ``MBodyImpl.call then `arg else `original)
    return
  if c == ``BodyImplementation.bind || c == ``MBodyImpl.bind || c == ``BodyImplementation.bindBody || c == ``MBodyImpl.bindBody then
    if c == ``BodyImplementation.bindBody || c == ``MBodyImpl.bindBody then
      let left ← argNamed e `left
      let right ← argNamed e `right
      let hl ← argNamed e `hl
      let hr ← argNamed e `hr
      unless hl.isAppOfArity ``Eq.refl 2 && hl.appArg! == left && hr.isLambda && right.isLambda &&
          hr.bindingBody!.isAppOfArity ``Eq.refl 2 && hr.bindingBody!.appArg! == right.bindingBody! do
        throwError "expected pointwise reflexivity on both bodies"
    walk inst getOwnEqn hyps (← argNamed e `f)
    walk inst getOwnEqn hyps (← argNamed e `g)
  else if c == ``BodyImplementation.of_eq then
    checkEquation getOwnEqn hyps (← argNamed e `h)
    walk inst getOwnEqn hyps (← argNamed e `b)
  else if c == ``MBodyImpl.of_eq then
    checkEquation getOwnEqn hyps (← argNamed e `h)
    walk inst getOwnEqn hyps (← argNamed e `m)
  else if c == ``BodyImplementation.dite || c == ``MBodyImpl.dite then
    for branch in [← argNamed e `t, ← argNamed e `e] do
      let (inner, body) ← enter hyps branch true
      walk inst getOwnEqn inner body
  else if c == ``BodyImplementation.fix then
    walk inst getOwnEqn hyps (← argNamed e `member)
  else if c == ``MBodyImpl.ofBody then
    walk inst getOwnEqn hyps (← argNamed e `b)
  else if c == ``BodyImplementation.mk || c == ``MBodyImpl.mk then
    walkProof inst getOwnEqn hyps (← argNamed e `body) (← argNamed e `recovers)
  else
    throwError "{c} is not a host combinator, in {e}"

/-- Walk the recovery field of a structure instance against its body: another core's recovery, or a case split whose
cases are the recoveries of walked trees, on the same discriminant as the body's own case split. The body is part of
the core, so the discriminant passes the core's refusal gate. -/
partial def walkProof (inst : Name) (getOwnEqn : MetaM (Option Name)) (hyps : FVarIdSet) (body p : Expr) : MetaM Unit := do
  let (hyps, p) ← enter hyps p false
  let some c := p.getAppFn.constName? | throwError "expected a recovery, got {p}"
  if ← isRecovery inst c then return
  if isCasesOnRecursor (← getEnv) c then
    let ind ← checkCaseSplit c
    let major := ind.numParams + 1
    let (_, body) ← enter hyps body false
    unless body.isAppOf c && body.getAppNumArgs == p.getAppNumArgs && body.getAppArgs[major]! == p.getAppArgs[major]! do
      throwError "the case split {c} of a recovery is not its body's, on the same discriminant: {body}"
    let minors := p.getAppArgs.extract (major + 1) p.getAppNumArgs
    unless minors.size == ind.ctors.length do throwError "{c} is not fully applied in {p}"
    for m in minors do
      let (inner, m) ← enter hyps m false
      if m.isAppOfArity ``BodyImplementation.recoversBody 7 || m.isAppOfArity ``MBodyImpl.recoversBody 11 then
        let b ← argNamed m `b
        let h ← argNamed m `h
        unless h.isAppOfArity ``Eq.refl 2 && h.appArg! == b do
          throwError "expected reflexivity on the case body"
      else unless m.isAppOf ``BodyImplementation.recovers || m.isAppOf ``MBodyImpl.recovers do
        throwError "a case of {c} is not a combinator tree's recovery: {m}"
      walk inst getOwnEqn inner (← argNamed m `self)
    return
  throwError "the recovery {p} is neither another core's recovery nor a casesOn of combinator trees"

end

/-- The unfolding equation of the source function a recovery's statement names. -/
def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | e => e

/-- Extract the head constant of a recovery's `original` statement, verifying it states `Recovers` or `MBodyRecovers`. -/
def recoveryTargetHead (type : Expr) : MetaM (Option Name) := do
  let stmt := stripForalls type
  let original ← if stmt.isAppOf ``Leap.Host.Recovers then argNamed stmt `original
    else if stmt.isAppOf ``Leap.Host.Occurrence.MBodyRecovers then argNamed stmt `original
    else throwError "a recovery states {stmt}"
  return original.headBeta.getAppFn.constName?

/-- Structural equality of expressions ignoring metadata and binder names/infos (no `isDefEq`, no unfolding). -/
partial def exprStructEq (a b : Expr) : Bool :=
  match a.consumeMData, b.consumeMData with
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const c₁ us₁, .const c₂ us₂ => c₁ == c₂ && us₁ == us₂
  | .app f₁ a₁, .app f₂ a₂ => exprStructEq f₁ f₂ && exprStructEq a₁ a₂
  | .lam _ d₁ b₁ _, .lam _ d₂ b₂ _ => exprStructEq d₁ d₂ && exprStructEq b₁ b₂
  | .forallE _ d₁ b₁ _, .forallE _ d₂ b₂ _ => exprStructEq d₁ d₂ && exprStructEq b₁ b₂
  | .letE _ t₁ v₁ b₁ _, .letE _ t₂ v₂ b₂ _ =>
    exprStructEq t₁ t₂ && exprStructEq v₁ v₂ && exprStructEq b₁ b₂
  | .lit l₁, .lit l₂ => l₁ == l₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ == s₂ && i₁ == i₂ && exprStructEq e₁ e₂
  | _, _ => false

def stripHeadForalls (e : Expr) (n : Nat := 0) : Nat × Expr :=
  match e with
  | .forallE _ _ b _ => stripHeadForalls b (n + 1)
  | _ => (n, e)

def countHeadForalls (e : Expr) : Nat := (stripHeadForalls e).1

/-- Cached validated explicit-fixpoint group data for a single `check_host_reads` invocation: the validated `FixInfo`,
its O(n) right-nested `PProd` slot-to-getter map, and member index map. -/
structure ExplicitGroupCacheEntry where
  info : Leap.Refinement.Fixpoint.FixInfo
  projToGetter : Std.HashMap Expr Name
  idxOf : Std.HashMap Name Nat

def buildExplicitGroupCacheEntry (info : Leap.Refinement.Fixpoint.FixInfo) : ExplicitGroupCacheEntry := Id.run do
  let n := info.declNames.size
  let mut projToGetter : Std.HashMap Expr Name := {}
  let mut idxOf : Std.HashMap Name Nat := {}
  let mut cur := mkBVar 0
  for j in [:n] do
    let nm := info.declNames[j]!
    idxOf := idxOf.insert nm j
    let slot := if j + 1 < n then Expr.proj ``PProd 0 cur else cur
    projToGetter := projToGetter.insert slot nm
    if j + 1 < n then cur := Expr.proj ``PProd 1 cur
  return ⟨info, projToGetter, idxOf⟩

/-- Structurally verify a declared `f.eq_def` theorem for an explicit `Lean.Order.fix` group member directly against
the validated packed functional `info.components` (independent of the equation's proof or supplied callee list; no
`isDefEq`, no `simp`, no `whnf`, no unfolding of the open helper). -/
def checkExplicitUnfoldEqn (env : Environment) (f : Name) (entry : ExplicitGroupCacheEntry)
    (eqNm : Name) : MetaM Unit := do
  let info := entry.info
  let some eqInfo := env.find? eqNm
    | throwError "missing unfolding theorem {eqNm} for {f}"
  if env.getModuleIdxFor? eqNm != env.getModuleIdxFor? f then
    throwError "unfolding theorem {eqNm} must be declared in the same module as {f}"
  -- In Lean 4's module system, theorems imported from a `module` without `import all` are exposed as
  -- `axiomInfo` in the public `.olean`; local declarations in the current module must still be `thmInfo`.
  match eqInfo with
  | .thmInfo _ => pure ()
  | .axiomInfo ai =>
    if (env.getModuleIdxFor? eqNm).isNone || ai.isUnsafe || !Lean.wasOriginallyTheorem env eqNm then
      throwError "missing unfolding theorem {eqNm} for {f}"
    if (← Lean.collectAxioms eqNm).contains eqNm then
      throwError "missing unfolding theorem {eqNm} for {f}"
  | _ => throwError "missing unfolding theorem {eqNm} for {f}"
  unless eqInfo.levelParams.isEmpty do throwError "unexpected universe parameters on {eqNm}"
  let some idx := entry.idxOf[f]? | throwError "{f} not in fixpoint group {info.declNameNonRec}"
  unless info.declNames.size == info.components.size && idx < info.components.size do
    throwError "missing component {idx} for {f} in {info.declNameNonRec}"
  let part := info.components[idx]!
  let calleeConsts ← part.getAppArgs.mapM fun slot => do
    let some g := entry.projToGetter[slot]?
      | throwError "unvalidated callee slot {slot} in {info.declNameNonRec} at {idx}"
    pure (mkConst g)
  let expectedApp := mkAppN part.getAppFn calleeConsts
  let expectedArity := countHeadForalls (← getConstInfo f).type
  let (arity, eqTy) := stripHeadForalls eqInfo.type
  unless arity == expectedArity do
    throwError "{eqNm}: expected {expectedArity} arguments for {f}, got {arity}"
  let some (_, lhs, rhs) := eqTy.eq? | throwError "{eqNm} is not an equality: {eqTy}"
  let bvars := (Array.range arity).map fun i => mkBVar (arity - 1 - i)
  let expectedLhs := mkAppN (mkConst f) bvars
  let expectedRhs := mkAppN expectedApp bvars
  unless exprStructEq lhs expectedLhs do
    throwError "{eqNm}: LHS {lhs} does not match {expectedLhs}"
  unless exprStructEq rhs expectedRhs do
    throwError "{eqNm}: RHS {rhs} does not match expected fixpoint unfolding {expectedRhs}"

def ownEquationForWithCache (groupCache? : Option (IO.Ref (Std.HashMap Name ExplicitGroupCacheEntry)))
    (f? : Option Name) : MetaM (Option Name) := do
  let some f := f? | return none
  let env ← getEnv
  if let some ref := groupCache? then
    if let some entry := (← ref.get)[f]? then
      let eqNm := f ++ `eq_def
      checkExplicitUnfoldEqn env f entry eqNm
      return some eqNm
  if let some info ← Leap.Refinement.Fixpoint.fixInfo? env f then
    if info.components.isEmpty then
      if env.contains (f ++ `eq_def) then return some (f ++ `eq_def)
      return ← getUnfoldEqnFor? f (nonRec := true)
    else
      let entry := buildExplicitGroupCacheEntry info
      if let some ref := groupCache? then
        ref.modify fun m => info.declNames.foldl (fun acc nm => acc.insert nm entry) m
      let eqNm := f ++ `eq_def
      checkExplicitUnfoldEqn env f entry eqNm
      return some eqNm
  try getUnfoldEqnFor? f (nonRec := true) catch _ => return none

def ownEquationFor (f? : Option Name) : MetaM (Option Name) :=
  ownEquationForWithCache none f?

/-- The members of a mutual block's recovery family: recoveries of local members, indexed by nested `Fin.cases`. -/
partial def checkFamily (inst : Name) (e : Expr) : MetaM Unit := do
  let e := (stripLams e.headBeta).headBeta
  if e.isAppOf ``Fin.cases then
    -- `Fin.cases zero succ`, unapplied to its index.
    unless e.getAppNumArgs == 4 do throwError "Fin.cases applied to {e.getAppNumArgs} arguments in {e}"
    checkFamily inst e.getAppArgs[2]!
    checkFamily inst e.getAppArgs[3]!
  else if e.isAppOf ``Fin.elim0 then return
  else if let .const c [] := e then
    if (← isRecovery inst c) && c.getPrefix.getString! == "members" then return
    unless (← isRecovery inst c) && c.getPrefix.getString! == "member" do
      throwError "{c} is not a member's recovery"
  else
    let some c := e.getAppFn.constName? | throwError "expected a member's recovery, got {e}"
    unless (← isRecovery inst c) && (c.getPrefix.getString! == "member") do throwError "{c} is not a member's recovery"

def getMutSite : Name := `Leap.Host.Generated.Site.onceLockGetMut
def backSite : Name := `Leap.Host.Generated.Site.onceLockGetMutBack

/-- A read (`Body.read` or `MBody.read`) of a site whose constructor is `site`: the site's kind and its argument. -/
def readOf? (site : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOf ``Body.read || e.isAppOf ``MBody.read do return none
  let k := (← argNamed e (if e.isAppOf ``Body.read then `k else `site)).headBeta
  unless k.getAppFn.isConstOf site do return none
  return some (k.appArg!, ← argNamed e `arg)

/-- The reply `r` of `Prod.snd r` or `Prod.fst r`, at projection `i`. -/
def projOf? (i : Nat) (e : Expr) : Option FVarId :=
  match e with
  | .proj ``Prod j (.fvar r) => if i == j then some r else none
  | e =>
    let fn := if i == 0 then ``Prod.fst else ``Prod.snd
    if e.isAppOfArity fn 3 then (match e.appArg! with | .fvar r => some r | _ => none) else none

/-- The back function an `onceLockGetMut` reply hands out is confined to `onceLockGetMutBack` reads: a reply `r`
bound by a `bind` of that read occurs only as `r.1`, and as `r.2` only as the first component of the argument of an
`onceLockGetMutBack` read. -/
partial def confined (replies : Std.HashMap FVarId Expr) (e : Expr) : MetaM Unit := do
  let visitBinder (b : Expr) (kind : Option Expr) : MetaM Unit := do
    let x ← mkFreshFVarId
    confined (if let some k := kind then replies.insert x k else replies) (b.instantiate1 (.fvar x))
  match e with
  | .fvar f => if replies.contains f then throwError "the reply of an onceLockGetMut read escapes"
  | .lam _ t b _ | .forallE _ t b _ => confined replies t; visitBinder b none
  | .letE _ t v b _ => confined replies t; confined replies v; visitBinder b none
  | .mdata _ x => confined replies x
  | .proj _ _ x => if (projOf? 0 e).any (replies.contains ·) then return else confined replies x
  | .app .. =>
    if (projOf? 0 e).any (replies.contains ·) then return
    if let some (kind, arg) ← readOf? backSite e then
      let arg := arg.headBeta
      let some r := if arg.isAppOfArity ``Prod.mk 4 then projOf? 1 arg.appFn!.appArg! else none
        | throwError "an onceLockGetMutBack read whose function is not an onceLockGetMut reply's: {arg}"
      let some readKind := replies[r]?
        | throwError "an onceLockGetMutBack read whose function is not an onceLockGetMut reply's: {arg}"
      unless readKind == kind do
        throwError "an onceLockGetMutBack read at {kind} writes back an onceLockGetMut reply read at {readKind}"
      return ← confined replies arg.appArg!
    if e.isAppOf ``Body.bind || e.isAppOf ``MBody.bind then
      let (first, next) ← if e.isAppOf ``Body.bind then pure (← argNamed e `first, ← argNamed e `next)
        else pure (← argNamed e `b, ← argNamed e `g)
      if let some (kind, _) ← readOf? getMutSite first.headBeta then
        confined replies first
        let .lam _ t b _ := next.headBeta | throwError "an onceLockGetMut reply is not bound by a binder: {next}"
        confined replies t
        return ← visitBinder b (some kind)
    confined replies e.getAppFn
    for a in e.getAppArgs do confined replies a
  | _ => pure ()

/-- The core a recovery is for satisfies the confinement. -/
def checkConfined (recovery : Name) : MetaM Unit := do
  let .defnInfo d ← getConstInfo recovery.getPrefix | throwError "{recovery} recovers no core definition"
  try confined {} d.value
  catch e => throwError "{recovery.getPrefix}: {e.toMessageData}"

/-- Walk one recovery of the host instance `inst`. -/
def checkRecovery (inst n : Name)
    (groupCache? : Option (IO.Ref (Std.HashMap Name ExplicitGroupCacheEntry)) := none) : MetaM Unit := do
  checkConfined n
  let .thmInfo t ← getConstInfo n | throwError "{n} is not a theorem"
  let v := (stripLams t.value).headBeta
  if n.getPrefix.getString! == "members" then
    checkFamily inst v
    return
  let targetHead? ← recoveryTargetHead t.type
  if v.isAppOf ``BodyImplementation.recovers || v.isAppOf ``MBodyImpl.recovers ||
      v.isAppOfArity ``BodyImplementation.recoversBody 7 || v.isAppOfArity ``MBodyImpl.recoversBody 11 then
    if v.isAppOfArity ``BodyImplementation.recoversBody 7 || v.isAppOfArity ``MBodyImpl.recoversBody 11 then
      let b ← argNamed v `b
      let h ← argNamed v `h
      unless h.isAppOfArity ``Eq.refl 2 && h.appArg! == b && b.getAppFn.isConstOf n.getPrefix do
        throwError "{n} needs a reflexive comparison with its own body"
    let cache ← IO.mkRef (none : Option (Option Name))
    let getOwnEqn : MetaM (Option Name) := do
      if let some res := ← cache.get then return res
      let res ← ownEquationForWithCache groupCache? targetHead?
      cache.set (some res)
      return res
    walk inst getOwnEqn {} (← argNamed v `self)
  else if v.isAppOf ``Body.mutual_recovers then
    checkFamily inst (← argNamed v `hrec)
  else
    throwError "{n} is not the recovery of a combinator tree: {v}"

/-- Walk every recovery of the host instance `I` this module declares. -/
elab "check_host_reads " inst:ident : command => liftTermElabM do
  let inst := inst.getId
  requireModule inst `Recovers
  let groupCache ← IO.mkRef ({} : Std.HashMap Name ExplicitGroupCacheEntry)
  let mut count : Nat := 0
  for (n, info) in (← getEnv).constants.map₂ do
    if (bodyNs inst).isPrefixOf n && !n.isInternal && n.getString! == "recovers" then
      unless info matches .thmInfo _ do throwError "{n} is not a theorem"
      checkRecovery inst n (some groupCache)
      count := count + 1
  if count == 0 then throwError "this module declares no recovery of {inst}"
  logInfo m!"{count} recoveries of {inst} are combinator trees"

/-- Walk one named recovery of the host instance `I` (the controls). -/
elab "check_host_read " inst:ident n:ident : command => liftTermElabM do
  checkRecovery inst.getId (← realizeGlobalConstNoOverload n)

/-- A term the kernel cannot reduce further: an application of an axiom or opaque constant, or projection 0 of one. -/
def stuckOnSealed (e : Expr) : MetaM Bool := do
  let inner := match e with
    | .proj _ _ x => x
    | e => if e.isAppOfArity ``Subtype.val 3 then e.appArg! else e
  let some c := inner.getAppFn.constName? | return false
  return match (← getEnv).find? c with
    | some (.axiomInfo _) | some (.opaqueInfo _) => true
    | _ => false

/-- Whether `e` unconditionally performs a call the kernel cannot unfold or never returns: unfolded with the
kernel's full transparency, it is such a call, `fail`, `div`, or a `bind` whose first action is one of these. -/
partial def performsSealed (fuel : Nat) (e : Expr) : MetaM Bool := do
  if fuel == 0 then return false
  let e ← whnfCore e
  if ← stuckOnSealed e then return true
  -- A source that never returns has no reply to recover: a kind whose record method is `unreachable!()`.
  if e.isAppOf ``Aeneas.Std.Result.fail || e.isAppOf ``Aeneas.Std.Result.div then return true
  if e.isAppOfArity ``Bind.bind 6 then return ← performsSealed (fuel - 1) e.appFn!.appArg!
  if e.isAppOfArity ``Aeneas.Std.bind 4 then return ← performsSealed (fuel - 1) e.appFn!.appArg!
  if let some e' ← withTransparency .all <| reduceRecMatcher? e then return ← performsSealed (fuel - 1) e'
  match ← withTransparency .all <| unfoldDefinition? e with
  | some e' => performsSealed (fuel - 1) e'
  | none => return false

/-- Every closed value of a finite, non-recursive inductive type without parameters, or `none`. -/
partial def values (ty : Expr) : MetaM (Option (Array Expr)) := do
  let .const n _ := (← whnf ty).getAppFn | return none
  let .inductInfo ind ← getConstInfo n | return none
  unless ind.numParams == 0 && ind.numIndices == 0 && !ind.isRec && ind.levelParams.isEmpty do return none
  let mut out := #[]
  for c in ind.ctors do
    let some vs ← forallTelescope (← getConstInfo c).type fun xs _ => do
        let mut acc : Array (Array Expr) := #[#[]]
        for x in xs do
          let some xvs ← values (← inferType x) | return none
          acc := acc.flatMap fun pre => xvs.map pre.push
        return some (acc.map (mkAppN (.const c [])))
      | return none
    out := out ++ vs
  return some out

/-- The site type of the host instance `inst`: the inductive `Leap.Host.I.Site` names, through its abbreviations. -/
def instSiteType (inst : Name) : MetaM Name := do
  let t ← withTransparency .all <| whnf (mkConst (`Leap.Host ++ inst ++ `Site))
  let some n := t.constName? | throwError "the site type of {inst} is no inductive: {t}"
  return n

/-- The site constructors whose whole family `emb : S → Site` covers, for an inductive `S` without parameters or
indices: a constructor of `S` that `emb` maps, at fresh arguments and with the kernel's full transparency, to a site
constructor applied to exactly those arguments in order covers that constructor's family; and a site constructor whose
parameters are all of finite types is covered when every one of its instances is the image of an instance of `S`. -/
def coveredFamilies (inst : Name) (emb : Expr) : MetaM NameSet := do
  let .forallE _ dom _ _ ← whnf (← inferType emb) | throwError "{emb} is not a function"
  let .const d _ := (← whnf dom).getAppFn | throwError "the domain of {emb} is not an inductive type"
  let .inductInfo ind ← getConstInfo d | throwError "the domain {d} of {emb} is not an inductive type"
  unless ind.numParams == 0 && ind.numIndices == 0 && ind.levelParams.isEmpty do
    throwError "the domain {d} of {emb} has parameters or indices"
  let mut covered : NameSet := {}
  let mut images : Array Expr := #[]
  for c in ind.ctors do
    let parametric ← forallTelescope (← getConstInfo c).type fun xs _ => do
      let v ← withTransparency .all <| whnf (mkApp emb (mkAppN (.const c []) xs))
      return if v.getAppArgs == xs then v.getAppFn.constName? else none
    if let some site := parametric then covered := covered.insert site
    let some instances ← forallTelescope (← getConstInfo c).type fun xs _ => do
        let mut acc : Array (Array Expr) := #[#[]]
        for x in xs do
          let some vs ← values (← inferType x) | return none
          acc := acc.flatMap fun pre => vs.map pre.push
        return some acc
      | continue
    for args in instances do
      images := images.push (← withTransparency .all <| whnf (mkApp emb (mkAppN (.const c []) args)))
  let .inductInfo site ← getConstInfo (← instSiteType inst) | throwError "no site type"
  for c in site.ctors do
    if covered.contains c then continue
    let some instances ← forallTelescope (← getConstInfo c).type fun xs _ => do
        let mut acc : Array (Array Expr) := #[#[]]
        for x in xs do
          let some vs ← values (← inferType x) | return none
          acc := acc.flatMap fun pre => vs.map pre.push
        return some acc
      | continue
    let mut all := true
    for args in instances do
      unless ← images.anyM fun i => isDefEq i (mkAppN (.const c []) args) do all := false
    if all then covered := covered.insert c
  return covered

/-- Every rule of the host instance `I` is one `read` of the site it is named for, a site whose whole family the
instance's embedding `emb` covers: each read of a core of `I`, which the walk confines to `I`'s rules, is of a site of
`I`. -/
elab "check_host_rules " inst:ident &"within" emb:term : command => liftTermElabM do
  let inst := inst.getId
  requireModule inst `Rules
  let covered ← coveredFamilies inst (← instantiateMVars (← Term.elabTermAndSynthesize emb none))
  let siteType ← instSiteType inst
  let mut count : Nat := 0
  for (n, info) in (← getEnv).constants.map₂ do
    unless (ruleNs inst).isPrefixOf n && !n.isInternal do continue
    let .defnInfo d := info | throwError "the rule {n} is not a definition"
    let v := (stripLams d.value).headBeta
    unless v.isAppOf ``BodyImplementation.read do throwError "the rule {n} is not one read: {v}"
    let site := (← argNamed v `site).headBeta.getAppFn
    -- A rule is named for its site, `Rule.<site>`, or for its site at a kind constructor, `Rule.<site>.<kind>`.
    let some named := (n.components.drop (ruleNs inst).components.length).head? | throwError "the rule {n} has no name"
    unless site.isConstOf (siteType ++ named) do
      throwError "the rule {n} reads the site {site}"
    unless covered.contains site.constName! do
      throwError "the rule {n} reads the site {site}, whose family the embedding of {inst} does not cover"
    count := count + 1
  if count == 0 then throwError "the module declares no rule of {inst}"
  logInfo m!"{count} rules of {inst} are one read of their own site, in a family the embedding covers"

/-- Whether `emb` covers the whole family of the site constructor `site` (the controls). -/
elab "check_family_covered " inst:ident emb:term " at " site:ident : command => liftTermElabM do
  let covered ← coveredFamilies inst.getId (← instantiateMVars (← Term.elabTermAndSynthesize emb none))
  let s ← realizeGlobalConstNoOverload site
  unless covered.contains s do throwError "the embedding does not cover the family {s}"
  logInfo m!"the embedding covers the family {s}"

/-- The site constructors the rules of the host instance `inst` read. -/
def ruleSites (inst : Name) : MetaM (Array Name) := do
  let mut out := #[]
  for (n, info) in (← getEnv).constants.map₂ do
    let .defnInfo d := info | continue
    unless (ruleNs inst).isPrefixOf n && !n.isInternal do continue
    let v := (stripLams d.value).headBeta
    if v.isAppOf ``BodyImplementation.read then
      if let some c := (← argNamed v `site).headBeta.getAppFn.constName? then out := out.push c
  return out

/-- The sites a rule of `inst` reads whose `sourceCall` does not reduce to a stand-in the kernel cannot unfold. -/
def transparentSites (inst : Name) : MetaM (Array (Name × Expr)) := do
  let mut out := #[]
  for ctor in ← ruleSites inst do
    let open_ ← forallTelescope (← getConstInfo ctor).type fun ps _ => do
      -- A site at every value of its kind parameters, so that a kind's dispatch reduces.
      let mut sites : Array (Array Expr) := #[#[]]
      for x in ps do
        let vs := (← values (← inferType x)).getD #[x]
        sites := sites.flatMap fun pre => vs.map pre.push
      sites.findSomeM? fun args => do
        let k := mkAppN (.const ctor []) args
        withLocalDeclD `a (mkApp (.const (`Leap.Host ++ inst ++ `Arg) []) k) fun a => do
          let call := mkApp2 (.const (`Leap.Host ++ inst ++ `sourceCall) []) k a
          if ← performsSealed 256 call then return none else return some call
    if let some call := open_ then out := out.push (ctor, call)
  return out

/-- Two site instances whose reduced argument and reply types agree: the host could not tell their calls apart, so a
label per instance would carry no information and nothing would pin a call to its label. -/
def collidingSites (inst : Name) : MetaM (Option (Expr × Expr)) := do
  let .inductInfo site ← getConstInfo (← instSiteType inst) | throwError "no site type"
  let mut seen : Array (Expr × Expr × Expr) := #[]
  for ctor in site.ctors do
    let instances ← forallTelescope (← getConstInfo ctor).type fun ps _ => do
      let mut sites : Array (Array Expr) := #[#[]]
      for x in ps do
        let vs := (← values (← inferType x)).getD #[x]
        sites := sites.flatMap fun pre => vs.map pre.push
      sites.mapM fun args => do
        let k := mkAppN (.const ctor []) args
        let arg ← Meta.reduce (mkApp (.const (`Leap.Host ++ inst ++ `Arg) []) k) (skipTypes := false)
        let reply ← Meta.reduce (mkApp (.const (`Leap.Host ++ inst ++ `Reply) []) k) (skipTypes := false)
        return (k, arg, reply)
    for (k, arg, reply) in instances do
      if let some (other, _, _) := seen.find? fun (_, a, r) => a == arg && r == reply then
        return some (other, k)
      seen := seen.push (k, arg, reply)
  return none

/-- Every site a rule of the host instance `I` reads has a `sourceCall` that reduces to an axiom, an opaque constant or
a sealed stand-in, except the listed sites, whose functions are confined. A site no rule reads is read by no core. -/
elab "check_site_heads " inst:ident &"except" "[" confined:ident,* "]" : command => liftTermElabM do
  let inst := inst.getId
  requireModule inst `Rules
  if (← ruleSites inst).isEmpty then throwError "the module declares no rule of {inst}"
  let confined ← confined.getElems.mapM fun id => realizeGlobalConstNoOverload id
  let open_ ← transparentSites inst
  for (s, call) in open_ do
    unless confined.contains s do throwError "the site {s} calls a stand-in the kernel can unfold: {call}"
  for s in confined do
    unless open_.any (·.1 == s) do throwError "the confined site {s} calls a sealed stand-in; drop it from the list"
  if let some (a, b) ← collidingSites inst then throwError "the sites {a} and {b} have the same argument and reply types"
  logInfo m!"every site a rule of {inst} reads but {confined} calls a stand-in the kernel cannot unfold, and no two sites have \
    the same argument and reply types"

/-- Walk an elaborated combinator tree of the host instance `I` (the controls). -/
elab "check_host_tree " inst:ident t:term : command => liftTermElabM do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize t none)
  walk inst.getId (pure none) {} e
  logInfo m!"a combinator tree"

/-- Check an elaborated core term's confinement (the controls). -/
elab "check_confined_term " t:term : command => liftTermElabM do
  confined {} (← instantiateMVars (← Term.elabTermAndSynthesize t none))
  logInfo m!"the back functions are confined"

/-- Whether a function's value at fresh arguments reduces to a stand-in the kernel cannot unfold (the controls). -/
elab "check_stuck_term " t:term : command => liftTermElabM do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize t none)
  lambdaTelescope e fun _ b => do
    unless ← performsSealed 256 b do
      throwError "the term calls a stand-in the kernel can unfold"
  logInfo m!"a sealed call"

/-- Elaborate a command that must fail with an error containing `expected`; its effects are discarded. -/
elab "fails_closed " expected:str cmd:command : command => do
  let s ← get
  let before := s.messages.toList.length
  elabCommand cmd
  let new := (← get).messages.toList.drop before |>.filter (·.severity == .error)
  set s
  let texts ← new.mapM (·.data.toString)
  unless texts.any (fun t => (t.splitOn expected.getString).length > 1) do
    throwError "the control did not fail with {expected}: {texts}"
  logInfo m!"the control fails: {texts}"

end Leap.Host.ReadCheck
