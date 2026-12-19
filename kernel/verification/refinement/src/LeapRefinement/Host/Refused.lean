module

public meta import Lean

/-!
# Symbols no generated core may name

`refuse_in_cores [s₁, …] with [r₁, …]` checks every constant the current module declares, of any kind, and the extra
roots `rⱼ`: no constant in their transitive closure is one of the `sᵢ`. The closure follows, from each constant, the
constants named anywhere in its type; in the value of a definition or opaque constant; an inductive type's
constructors and mutual block; a constructor's type; a recursor's block and the right-hand sides of its rules; and
the structure of every primitive projection. Nothing is erased: types, proofs inside values, and arguments are all
followed. Only the value of a theorem is not, which no value depends on.

Under Lean's module system, an imported definition or opaque whose body is not exposed appears to the importing module
as an `.axiomInfo` entry. Both closures (`edges` for `refuse_in_cores`/`refuse_in_arms`/`unreached` and `valueEdges`
for `check_core_sites`, after its deliberate matcher/`casesOn` skip) fail closed if they reach an unexposed imported
definition (`wasOriginallyDefn`) or hidden opaque (`getOriginalConstKind? == some .opaque`) whose defining module could
reach a target: a module is exempt only if every target module transitively imports it through loaded edges (so acyclic
imports rule out any path to a target); every other module is marked if it is a target, imports a marked module, or has
an import not loaded in the current environment. Two narrow exceptions apply to hidden opaques: (1) genuine generated
sealed carriers `x.sealed` (`sealedCarrierSource?`, requiring `x`, `x.sealed`, and `x.source` to share one defining
module, `sealedBy` shape, matching universe parameters and binder count, and exact subtype tie to `x.source` applied to
those binders; `valueEdges` follows `x.source`), and (2) the two reviewed iteration-order opaques
`KernelModel.mapOrderVal` and `KernelModel.setOrderVal` in `KernelModel.Collections`.

A generated core is therefore a definition that does not mention the source it implements: its body is an unindexed
`Body α`, and its link to the source is a theorem in a module of its own. `gen-host-graph.py` emits the command, with
its `REFUSED` set, at the end of every core module it generates.

Every refused symbol is an axiom, an opaque constant, or a definition sealed by a `seal` directive of `aeneas/selection.txt`: its value
is projection 0 of an opaque constant applied to its own binders. The kernel cannot unfold any of them, so a core
cannot type against a source occurrence of one without a read. The opaque constant and the `source` definition of a
sealed symbol are refused with it.

`check_core_sites I within emb`, at the end of every core module of the host instance `I` (`Generated`, the fine
host, or `Pure`), checks that the cores of `I` read only `I`'s sites: the closure of every constant the module
declares, through the values of definitions, opaque constants and recursor rules, names no site constructor outside
the image of `emb : S → Site` and no constant of another instance's core, recovery or rule modules. A site is data, so
a core computes a site it reads only from a constructor named in some value; types name constructors without
computing a site, and the closure does not follow them.
-/

public meta section

open Lean Elab Command Meta

namespace Leap.Host.Refused

/-- The constants an expression names, with the structure of every primitive projection. -/
def exprConsts (e : Expr) : MetaM NameSet := do
  let found ← IO.mkRef ({} : NameSet)
  e.forEach fun sub => match sub with
    | .const n _ => found.modify (·.insert n)
    | .proj s _ _ => found.modify (·.insert s)
    | _ => pure ()
  found.get

/-- The constants one declaration leads to. -/
def edges (info : ConstantInfo) : MetaM NameSet := do
  let mut out ← exprConsts info.type
  match info with
  | .defnInfo d => out := out.append (← exprConsts d.value)
  | .opaqueInfo o => out := out.append (← exprConsts o.value)
  | .inductInfo i => out := (i.ctors ++ i.all).foldl (·.insert ·) out
  | .ctorInfo c => out := out.insert c.induct
  | .recInfo r =>
    out := r.all.foldl (·.insert ·) out
    for rule in r.rules do out := out.append (← exprConsts rule.rhs)
  | _ => pure ()
  return out

/-- Imported modules that may transitively depend on any module in `targetMods`, accounting for private imports not
loaded into the current environment. By import acyclicity, a module is exempt only when every target module
transitively imports it through loaded edges (so it is a strict ancestor of every target and cannot import any target).
Every other module is marked if it is a target, has an import not loaded in `env`, or imports a marked module. -/
def modulesSeeingTargets (env : Environment) (targetMods : Std.HashSet Nat) : Array Bool := Id.run do
  let mdata := env.header.moduleData
  let n := mdata.size
  if targetMods.isEmpty then
    return Array.replicate n false
  let strictAncestors (root : Nat) : Array Bool := Id.run do
    let mut visited := Array.replicate n false
    let mut stack : Array Nat := #[]
    if root < n then
      for imp in mdata[root]!.imports do
        if let some j := env.getModuleIdx? imp.module then
          let jn := j.toNat
          if jn < n && !visited[jn]! then
            visited := visited.set! jn true
            stack := stack.push jn
    while !stack.isEmpty do
      let u := stack.back!
      stack := stack.pop
      for imp in mdata[u]!.imports do
        if let some j := env.getModuleIdx? imp.module then
          let jn := j.toNat
          if jn < n && !visited[jn]! then
            visited := visited.set! jn true
            stack := stack.push jn
    return visited
  let mut exempt := Array.replicate n true
  for t in targetMods do
    let anc := strictAncestors t
    for i in [:n] do
      if exempt[i]! && !anc[i]! then
        exempt := exempt.set! i false
  let mut canSee := Array.replicate n false
  let mut changed := true
  while changed do
    changed := false
    for i in [:n] do
      if !canSee[i]! && !exempt[i]! then
        let hit := targetMods.contains i ||
          mdata[i]!.imports.any fun imp =>
            match env.getModuleIdx? imp.module with
            | some j => if j.toNat < n then canSee[j.toNat]! else true
            | none => true
        if hit then
          canSee := canSee.set! i true
          changed := true
  return canSee

def modulesSeeingNames (env : Environment) (names : NameSet) : Array Bool :=
  let targetMods := names.foldl (init := ({} : Std.HashSet Nat)) fun acc nm =>
    match env.getModuleIdxFor? nm with
    | some idx => acc.insert idx.toNat
    | none => acc
  modulesSeeingTargets env targetMods

/-- The opaque constant a sealed definition projects: its value is, under its binders `xs`, projection 0 of `c xs`
(as `Subtype.val` or as a primitive projection), with `c` an opaque constant or axiom. -/
def sealedBy (env : Environment) (d : DefinitionVal) : Option Name := do
  let mut body := d.value
  let mut n := 0
  while body.isLambda do
    body := body.bindingBody!
    n := n + 1
  let sealed ← match body with
    | .proj ``Subtype 0 x => some x
    | e => if e.isAppOfArity ``Subtype.val 3 then some e.appArg! else none
  let .const c us := sealed.getAppFn | none
  guard (us == d.levelParams.map Level.param)
  guard (sealed.getAppArgs == (List.range n).reverse.toArray.map Expr.bvar)
  -- An importing module sees an opaque constant of the module system as an axiom: either is irreducible.
  match env.find? c with
  | some (.opaqueInfo _) | some (.axiomInfo _) => return c
  | _ => none

/-- If `n` is a genuine sealed stand-in carrier `x.sealed`, return its paired `x.source`.
Verifies: `n`, `x`, and `x.source` share one defining module; `sealedBy env x == some n` with matching universe
parameters and binder count; and `n`'s type is `{ r : α // r = @x.source.{us} x₀ … x_{k-1} }` applied to the exact
same binders. -/
def sealedCarrierSource? (env : Environment) (n : Name) : Option Name := do
  let .str base "sealed" := n | none
  let src := base ++ `source
  let some modN := env.getModuleIdxFor? n | none
  guard (env.getModuleIdxFor? base == some modN && env.getModuleIdxFor? src == some modN)
  let some (.defnInfo d) := env.find? base | none
  guard (sealedBy env d == some n)
  let some info := env.find? n | none
  guard (info.levelParams == d.levelParams)
  let some srcInfo := env.find? src | none
  guard (srcInfo.levelParams == d.levelParams)
  let lamArity := Id.run do
    let mut b := d.value
    let mut m := 0
    while b.isLambda do
      b := b.bindingBody!
      m := m + 1
    return m
  let (k, retTy) := Id.run do
    let mut e := info.type.consumeMData
    let mut k := 0
    while e.isForall do
      e := e.bindingBody!.consumeMData
      k := k + 1
    return (k, e)
  guard (k == lamArity)
  guard (retTy.isAppOfArity ``Subtype 2)
  let pred := retTy.appArg!.consumeMData
  let .lam _ _ eqBody _ := pred | none
  let some (_, lhs, rhs) := eqBody.consumeMData.eq? | none
  guard (lhs.consumeMData == .bvar 0)
  let us := info.levelParams.map Level.param
  let bvars := (Array.range k).map fun i => Expr.bvar (k - i)
  let expectedRhs := mkAppN (.const src us) bvars
  guard (rhs.consumeMData == expectedRhs)
  return src

/-- The path from `root` to the first refused constant its closure under `edges` reaches. Constants whose closure is
known to reach no refused symbol are not followed again, and a closure that reaches none joins them. Throws if the walk
reaches an unexposed imported definition (`wasOriginallyDefn`) or hidden non-sealed opaque (`getOriginalConstKind? ==
some .opaque`) from a module in `canSeeTarget`, unless `skipHidden n` holds (e.g. matchers/`casesOn` in `valueEdges`). -/
def reachesRefused (edges : ConstantInfo → MetaM NameSet) (refused : Name → Bool) (canSeeTarget : Array Bool)
    (safe : IO.Ref NameSet) (root : Name) (skipHidden : Name → Bool := fun _ => false) : MetaM (Option (List Name)) := do
  let env ← getEnv
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut queue : Array Name := #[root]
  let mut head := 0
  let known ← safe.get
  let tracePath (leaf : Name) (par : Std.HashMap Name Name) : List Name := Id.run do
    let mut path := [leaf]
    let mut cur := leaf
    while cur != root do
      cur := par.getD cur root
      path := cur :: path
    return path
  while h : head < queue.size do
    let n := queue[head]
    head := head + 1
    if refused n then
      return some (tracePath n parent)
    if known.contains n then continue
    let some info := env.find? n | continue
    if info matches .axiomInfo _ && !skipHidden n then
      if let some idx := env.getModuleIdxFor? n then
        if idx.toNat < canSeeTarget.size && canSeeTarget[idx.toNat]! then
          let modNm := env.allImportedModuleNames[idx.toNat]!
          if Lean.wasOriginallyDefn env n then
            throwError "cannot audit unexposed definition {n} (from module {modNm}) reachable from {root}: {tracePath n parent}"
          -- Pure model opaques in `KernelModel.Collections` that witness unspecified `HashMap`/`HashSet`
          -- iteration order via `List.Perm` without mentioning any host site.
          let allowedModelOpaque :=
            modNm == `KernelModel.Collections &&
              (n == `KernelModel.mapOrderVal || n == `KernelModel.setOrderVal)
          if Lean.getOriginalConstKind? env n == some .opaque && (sealedCarrierSource? env n).isNone && !allowedModelOpaque then
            throwError "cannot audit hidden opaque {n} (from module {modNm}) reachable from {root}: {tracePath n parent}"
    for m in ← edges info do
      unless seen.contains m do
        seen := seen.insert m
        parent := parent.insert m n
        queue := queue.push m
  safe.modify fun s => seen.foldl (·.insert ·) s
  return none

/-- A refused symbol is an axiom, an opaque constant or a sealed definition, whose opaque constant and `source`
definition are refused with it. Any other definition is an error: the kernel could unfold it. -/
def refusedClosure (env : Environment) (names : Array Name) : Except MessageData NameSet := do
  let mut refused : NameSet := {}
  for x in names do
    refused := refused.insert x
    match env.find? x with
    | some (.axiomInfo _) | some (.opaqueInfo _) => pure ()
    | some (.defnInfo d) =>
      let some c := sealedBy env d | throw m!"the refused {x} is a definition the kernel can unfold"
      refused := refused.insert c
      if env.contains (x ++ `source) then refused := refused.insert (x ++ `source)
    | _ => throw m!"the refused {x} is neither an axiom, an opaque constant nor a sealed definition"
  return refused

/-- Fail on the first root whose closure reaches a refused symbol. -/
def checkRoots (names : Array Name) (roots : Array Name) : CommandElabM Unit := do
  let refused ← match refusedClosure (← getEnv) names with
    | .ok r => pure r
    | .error e => throwError e
  let canSee := modulesSeeingNames (← getEnv) refused
  let safe ← IO.mkRef ({} : NameSet)
  for n in roots do
    if let some path ← liftTermElabM (reachesRefused edges refused.contains canSee safe n) then
      throwError "{n} reaches the refused symbol {path.getLast!}: {path}"
  logInfo m!"{roots.size} constants reach no refused symbol"

/-- Fail on the first definition of this module, or listed extra root, whose closure reaches a refused symbol. A
theorem runs nothing: a core's equation states the core's value, which its definition already checks. -/
elab "refuse_in_cores " "[" names:ident,* "]" " with " "[" extra:ident,* "]" : command => do
  let listed ← names.getElems.mapM fun id => liftCoreM (realizeGlobalConstNoOverload id)
  let mut roots : Array Name := #[]
  for (n, info) in (← getEnv).constants.map₂ do
    unless info.isTheorem do roots := roots.push n
  for id in extra.getElems do
    roots := roots.push (← liftCoreM (realizeGlobalConstNoOverload id))
  checkRoots listed roots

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

/-- Whether `c` is declared by a module under `pfx`. -/
def declaredUnder (pfx c : Name) : MetaM Bool := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? c | return false
  return pfx.isPrefixOf env.allImportedModuleNames[idx.toNat]!

/-- `e` with the auxiliary proofs that elaborating `owner` abstracted (`owner._proof_n`) unfolded at its head. -/
partial def unfoldAuxProofs (owner : Name) (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  let .const c us := e.getAppFn | return e
  unless owner.isPrefixOf c && c.isInternal do return e
  -- The module's own view: a public theorem's exported view is an axiom.
  let .thmInfo info ← withoutExporting (getConstInfo c) | throwError "the auxiliary proof {c} is no theorem"
  unfoldAuxProofs owner ((info.value.instantiateLevelParams info.levelParams us).beta e.getAppArgs)

/-- Every arm equation of `arms` (each `ArmEquation.mk` in its value) implements its source either by a derived core
with its recovery, from the gated core modules and the walked recovery modules, or by lifting a source term whose
closure reaches no refused symbol. The arm equations name their sources by design, so the module-wide gate does not
apply to them. -/
elab "refuse_in_arms " "[" names:ident,* "]" " at " arms:ident : command => do
  let listed ← names.getElems.mapM fun id => liftCoreM (realizeGlobalConstNoOverload id)
  let refused ← match refusedClosure (← getEnv) listed with
    | .ok r => pure r
    | .error e => throwError e
  let armsName ← liftCoreM (realizeGlobalConstNoOverload arms)
  let some value := (← getConstInfo armsName).value? | throwError "{armsName} has no value"
  let canSee := modulesSeeingNames (← getEnv) refused
  let safe ← IO.mkRef ({} : NameSet)
  let count ← liftTermElabM do
    let found ← IO.mkRef (#[] : Array Expr)
    let arity := (← getConstInfo `Leap.EndStatement.ArmEquation.mk).type.getForallBinderNames.length
    -- Each full application; its spine's partial applications are visited too.
    value.forEach fun e => do
      if e.isAppOfArity `Leap.EndStatement.ArmEquation.mk arity then found.modify (·.push e)
    let found ← found.get
    if found.isEmpty then throwError "{armsName} has no arm equation"
    -- Every arm is an `ArmEquation.mk` the walk reads: no other constant of the value builds an arm equation.
    let rec conclusion : Expr → Expr
      | .forallE _ _ b _ => conclusion b
      | e => e
    for c in (← exprConsts value) do
      if c != `Leap.EndStatement.ArmEquation.mk &&
          (conclusion (← getConstInfo c).type).isConstOf `Leap.EndStatement.ArmEquation then
        throwError "{c} builds an arm equation of {armsName} that is no ArmEquation.mk"
    for arm in found do
      let body := (← argNamed arm `body).headBeta
      if body.isAppOf `Leap.Host.Implementation.lift then
        for c in (← exprConsts (← argNamed body `f)) do
          if let some path ← reachesRefused edges refused.contains canSee safe c then
            throwError "a lifted arm reaches the refused symbol {path.getLast!}: {path}"
      else if body.isAppOf `Leap.Host.Occurrence.BodyImplementation.implementation then
        let impl := (← argNamed body `b).headBeta
        unless impl.isAppOf `Leap.Host.Occurrence.BodyImplementation.mk do throwError "an arm body that is no core: {impl}"
        let some core := (← argNamed impl `body).getAppFn.constName? | throwError "an arm body that is no core: {impl}"
        let some recovery := (← unfoldAuxProofs armsName (← argNamed impl `recovers)).getAppFn.constName?
          | throwError "an arm body without a recovery: {impl}"
        unless ← declaredUnder `LeapRefinement.Host.Generated.Bodies core do
          throwError "the arm core {core} is not declared by a gated core module"
        for c in (← exprConsts (mkAppN (mkConst `Unit) (← argNamed impl `body).getAppArgs)) do
          if let some path ← reachesRefused edges refused.contains canSee safe c then
            throwError "an argument of the arm core {core} reaches the refused symbol {path.getLast!}: {path}"
        unless recovery == core ++ `recovers && (← declaredUnder `LeapRefinement.Host.Generated.Recovers recovery) do
          throwError "the arm recovery {recovery} is not {core}'s from a walked recovery module"
      else throwError "an arm body that is neither a lifted source nor a derived core: {body}"
    return found.size
  logInfo m!"{count} arm equations lift only device-free sources or use derived cores"

/-- The site type of the host instance `inst`: the inductive `Leap.Host.I.Site` names, through its abbreviations. -/
def siteType (inst : Name) : MetaM Name := do
  let t ← withTransparency .all <| whnf (mkConst (`Leap.Host ++ inst ++ `Site))
  let some n := t.constName? | throwError "the site type of {inst} is no inductive: {t}"
  return n

/-- The site constructors in the image of `emb : S → Site`, for an inductive `S` without parameters or indices: each
of `S`'s constructors at fresh arguments, mapped by `emb` and reduced with the kernel's full transparency, must be a
site constructor's application. -/
def siteImage (inst : Name) (emb : Expr) : MetaM NameSet := do
  let siteType ← siteType inst
  let .forallE _ dom cod _ ← whnf (← inferType emb) | throwError "{emb} is not a function"
  unless (← withTransparency .all <| whnf cod).isConstOf siteType do throwError "{emb} does not map into {siteType}"
  let .const d _ := (← whnf dom).getAppFn | throwError "the domain of {emb} is not an inductive type"
  let .inductInfo ind ← getConstInfo d | throwError "the domain {d} of {emb} is not an inductive type"
  unless ind.numParams == 0 && ind.numIndices == 0 && ind.levelParams.isEmpty do
    throwError "the domain {d} of {emb} has parameters or indices"
  let .inductInfo site ← getConstInfo siteType | throwError "no site type {siteType}"
  let mut out : NameSet := {}
  for c in ind.ctors do
    let image ← forallTelescope (← getConstInfo c).type fun xs _ => do
      let v ← withTransparency .all <| whnf (mkApp emb (mkAppN (.const c []) xs))
      let some h := v.getAppFn.constName? | throwError "{emb} maps {c} to {v}, which is no site"
      unless site.ctors.contains h do throwError "{emb} maps {c} to {v}, which is no site"
      return h
    out := out.insert image
  return out

/-- Whether `c` is declared by a core, recovery or rule module of a host instance other than `inst`. -/
def ofOtherInstance (env : Environment) (inst c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => false
  | some idx => match env.allImportedModuleNames[idx.toNat]!.components with
    | `LeapRefinement :: `Host :: other :: kind :: _ => other != inst && [`Bodies, `Recovers, `Rules].contains kind
    | _ => false

/-- The constants the value of one declaration names: a definition's or opaque constant's value and the right-hand
sides of a recursor's rules. A site is data, so a term computes one only by naming its constructor in a value; types
name constructors without computing a site. A matcher or `casesOn` returns only the alternatives its caller passes,
so its value, whose motive names every constructor of the type it matches, is not followed. -/
def valueEdges (info : ConstantInfo) : MetaM NameSet := do
  let env ← getEnv
  if isMatcherCore env info.name || isCasesOnRecursor env info.name then return {}
  match info with
  | .defnInfo d => exprConsts d.value
  | .opaqueInfo o => exprConsts o.value
  | .axiomInfo _ =>
    if let some src := sealedCarrierSource? env info.name then return ({} : NameSet).insert src
    else return {}
  | .recInfo r => r.rules.foldlM (fun out rule => do return out.append (← exprConsts rule.rhs)) {}
  | _ => return {}

/-- Fail on the first root whose closure through values names a site constructor outside `allowed` or a constant of a
host instance other than `inst`. -/
def checkSites (inst : Name) (allowed : NameSet) (roots : Array Name) : MetaM Unit := do
  let siteType ← siteType inst
  let .inductInfo site ← getConstInfo siteType | throwError "no site type {siteType}"
  let env ← getEnv
  let refused (n : Name) := (site.ctors.contains n && !allowed.contains n) || ofOtherInstance env inst n
  let mut targetMods : Std.HashSet Nat := {}
  if let some idx := env.getModuleIdxFor? siteType then
    targetMods := targetMods.insert idx.toNat
  for i in [:env.allImportedModuleNames.size] do
    match env.allImportedModuleNames[i]!.components with
    | `LeapRefinement :: `Host :: other :: kind :: _ =>
      if other != inst && [`Bodies, `Recovers, `Rules].contains kind then
        targetMods := targetMods.insert i
    | _ => pure ()
  let canSee := modulesSeeingTargets env targetMods
  let safe ← IO.mkRef ({} : NameSet)
  for n in roots do
    if let some path ← reachesRefused valueEdges refused canSee safe n
        (skipHidden := fun c => isMatcherCore env c || isCasesOnRecursor env c) then
      throwError "{n} reaches {path.getLast!}, which is neither a site of {inst} nor its own: {path}"

/-- The cores and every other constant this module declares name only the sites in the image of `emb`, and no core,
recovery or rule of another host instance: the cores of the host instance `I` read only its sites. -/
elab "check_core_sites " inst:ident &"within" emb:term : command => do
  let inst := inst.getId
  let m := (← getEnv).mainModule
  unless (`LeapRefinement.Host ++ inst ++ `Bodies).isPrefixOf m do
    throwError "this command checks the Bodies of {inst}, but runs in {m}"
  let roots := (← getEnv).constants.map₂.toList.map (·.1) |>.toArray
  let allowed ← liftTermElabM do
    let allowed ← siteImage inst (← instantiateMVars (← Term.elabTermAndSynthesize emb none))
    checkSites inst allowed roots
    return allowed
  let cores := roots.filter fun n => (`Leap.Host ++ inst ++ `Body).isPrefixOf n && !n.isInternal
  if cores.isEmpty then throwError "this module declares no core of {inst}"
  logInfo m!"{cores.size} cores of {inst} read only the sites {allowed.toList}"

/-- The named constants name only the sites in the image of `emb` and no constant of a host instance other than `I`
(the controls). -/
elab "check_sites_of " inst:ident &"within" emb:term " at " "[" roots:ident,* "]" : command => liftTermElabM do
  let roots ← roots.getElems.mapM fun id => realizeGlobalConstNoOverload id
  checkSites inst.getId (← siteImage inst.getId (← instantiateMVars (← Term.elabTermAndSynthesize emb none))) roots
  logInfo m!"the constants read only sites of {inst.getId}"

/-- Fail on the first root whose closure (types and values, as `refuse_in_cores` follows them) reaches a listed item:
the statement, whose roots these are, uses none of them. -/
elab "unreached " "[" names:ident,* "]" " from " "[" roots:ident,* "]" : command => do
  let listed ← names.getElems.mapM fun id => liftCoreM (realizeGlobalConstNoOverload id)
  let roots ← roots.getElems.mapM fun id => liftCoreM (realizeGlobalConstNoOverload id)
  let unused := listed.foldl (·.insert ·) ({} : NameSet)
  let canSee := modulesSeeingNames (← getEnv) unused
  let safe ← IO.mkRef ({} : NameSet)
  for n in roots do
    if let some path ← liftTermElabM (reachesRefused edges unused.contains canSee safe n) then
      throwError "{n} reaches the unused {path.getLast!}: {path}"
  logInfo m!"{roots.size} roots reach none of the {listed.size} unused items"

end Leap.Host.Refused
