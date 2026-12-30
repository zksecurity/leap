module

public import Lean
import all Lean.Compiler.ClosedTermCache
import all Lean.Compiler.LCNF.AuxDeclCache
import all Lean.Compiler.LCNF.PhaseExt
import all Lean.Compiler.LCNF.PublicDeclsExt
import all Lean.Compiler.LCNF.Passes
import all Lean.Compiler.LCNF.Main
import all Lean.Compiler.LCNF.Check
import all Lean.Compiler.LCNF.ElimDead
import all Lean.Compiler.LCNF.Internalize
import all Lean.Compiler.LCNF.MonoTypes
import all Lean.Compiler.LCNF.ToImpureType
import all Lean.Compiler.IR.ToIR
import all Lean.Compiler.IR.CompilerM

public section

namespace Leap.ExeFlatLoop

open Lean Lean.Compiler.LCNF

private def maxShapeDepth : Nat := 4
private def maxShapeLeaves : Nat := 12
private def maxFlatParams : Nat := 20

private inductive FlatShape where
  | leaf (ty : Expr)
  | ctor (indName ctorName : Name) (numParams : Nat) (ty : Expr) (fields : Array FlatShape)
  deriving Inhabited

private partial def FlatShape.leafTypes : FlatShape → Array Expr
  | .leaf ty => if ty.isErased then #[] else #[ty]
  | .ctor _ _ _ _ fields => fields.foldl (init := #[]) fun acc f => acc ++ f.leafTypes

private partial def FlatShape.isExpanded : FlatShape → Bool
  | .leaf _ => false
  | .ctor .. => true

private partial def FlatShape.type : FlatShape → Expr
  | .leaf ty => ty
  | .ctor _ _ _ ty _ => ty

private partial def FlatShape.beq : FlatShape → FlatShape → Bool
  | .leaf t1, .leaf t2 => t1 == t2
  | .ctor i1 c1 p1 t1 f1, .ctor i2 c2 p2 t2 f2 =>
    i1 == i2 && c1 == c2 && p1 == p2 && t1 == t2 &&
    f1.size == f2.size && (Array.zip f1 f2).all fun (a, b) => a.beq b
  | _, _ => false

private instance : BEq FlatShape := ⟨FlatShape.beq⟩

private def peelReturnType (ty : Expr) (n : Nat) : Option Expr :=
  match n, ty with
  | 0, t => some t
  | k + 1, .forallE _ _ b _ => peelReturnType b k
  | k + 1, .mdata _ b => peelReturnType b (k + 1)
  | _, _ => none

/-- Single-constructor non-recursive non-builtin inductive eligible for flattening. -/
private def expandTypeOnce? (ty : Expr) : CoreM (Option (Name × Name × Nat × Array Expr)) := do
  let ty := ty.headBeta
  let .const indName _ := ty.getAppFn | return none
  if isRuntimeBuiltinType indName then return none
  let env ← getEnv
  let some (.inductInfo indVal) := env.find? indName | return none
  if indVal.isUnsafe || indVal.isRec || indVal.numIndices != 0 then return none
  let [ctorName] := indVal.ctors | return none
  let args := ty.getAppArgs
  if args.size != indVal.numParams then return none
  if (← hasTrivialStructure? indName).isSome then return none
  if (← hasTrivialImpureStructure? indName).isSome then return none
  let some (.ctorInfo ctorVal) := env.find? ctorName | return none
  if ctorVal.numFields == 0 then return none
  let layout ← try getCtorLayout ctorName
    catch e => match e with | .internal .. => throw e | .error .. => return none
  if !layout.ctorInfo.isRef then return none
  if layout.fieldInfo.any (fun f => f.spillDepth > 0) then return none
  let fieldTypes ← try
    let ctorBaseType ← getOtherDeclBaseType ctorName []
    let inst ← instantiateForall ctorBaseType args
    let raw := getParamTypes inst
    if raw.size != ctorVal.numFields then return none
    raw.mapM toMonoType
  catch e =>
    match e with | .internal .. => throw e | .error .. => return none
  if fieldTypes.all (·.isErased) then return none
  return some (indName, ctorName, ctorVal.numParams, fieldTypes)

private structure BodyInfo where
  hasSelfTailCall : Bool := false
  hasNonTailSelfUse : Bool := false
  hasLocalFun : Bool := false
  destructured : FVarIdHashSet := {}
  ctorDefs : Std.HashMap FVarId (Name × Array (Arg .pure)) := {}
  aliases : Std.HashMap FVarId FVarId := {}
  projOf : Std.HashMap FVarId (FVarId × Nat) := {}
  caseChildOf : Std.HashMap FVarId (FVarId × Nat) := {}
  jpParams : Std.HashMap FVarId (Array (Param .pure)) := {}
  jpCalls : Std.HashMap FVarId (Array (Array (Arg .pure))) := {}
  selfCalls : Array (Array (Arg .pure)) := #[]
  /-- Join points whose body can reach a self-call (directly or via other jps). -/
  jpReachesSelf : FVarIdHashSet := {}
  /-- Non-destructuring uses of variables on paths that can reach a self-call. -/
  loopUses : FVarIdHashSet := {}
  /-- Variables passed directly to a jp param `(jp, idx)` on a self-call-reaching path. -/
  jpFlows : Std.HashMap FVarId (Array (FVarId × Nat)) := {}
  /-- Variables passed directly to a self-call slot `idx`. -/
  selfFlows : Std.HashMap FVarId (Array Nat) := {}

private def resolveAlias (aliases : Std.HashMap FVarId FVarId) (x : FVarId) : FVarId :=
  go x 16
where
  go (cur : FVarId) : Nat → FVarId
    | 0 => cur
    | n + 1 =>
      match aliases[cur]? with
      | some next => go next n
      | none => cur

private partial def collectBodyInfo (env : Environment) (fnName : Name) (code : Code .pure) : BodyInfo :=
  let (info, _) := go code {}
  info
where
  isCtor (cName : Name) : Bool :=
    match env.find? cName with
    | some (.ctorInfo _) => true
    | _ => false

  markUsesInArg (arg : Arg .pure) (reachesSelf : Bool) (info : BodyInfo) : BodyInfo :=
    if !reachesSelf then info
    else match arg with
      | .fvar x => { info with loopUses := info.loopUses.insert (resolveAlias info.aliases x) }
      | _ => info

  markUsesInLetVal (v : LetValue .pure) (reachesSelf : Bool) (info : BodyInfo) : BodyInfo :=
    if !reachesSelf then info
    else match v with
      | .const _ _ args => args.foldl (fun i a => markUsesInArg a true i) info
      | .fvar x args =>
        let info := { info with loopUses := info.loopUses.insert (resolveAlias info.aliases x) }
        args.foldl (fun i a => markUsesInArg a true i) info
      | .proj _ _ _ | .lit _ | .erased => info

  go (c : Code .pure) (info : BodyInfo) : BodyInfo × Bool :=
    match c with
    | .let decl k =>
      match decl.value, k with
      | .const cName _ args, .return retId =>
        if cName == fnName then
          if retId == decl.fvarId then
            let info := { info with
              hasSelfTailCall := true
              selfCalls := info.selfCalls.push args
            }
            let info := Id.run do
              let mut inf := info
              for h : idx in [:args.size] do
                if let .fvar x := args[idx] then
                  let rx := resolveAlias inf.aliases x
                  inf := { inf with selfFlows := inf.selfFlows.insert rx ((inf.selfFlows.getD rx #[]).push idx) }
              return inf
            (info, true)
          else
            ({ info with hasNonTailSelfUse := true }, true)
        else
          let (info, reaches) := go k info
          let info := markUsesInLetVal decl.value reaches info
          (info, reaches)
      | .const cName _ args, _ =>
        if cName == fnName then
          ({ info with hasNonTailSelfUse := true }, true)
        else if isCtor cName then
          let info := { info with ctorDefs := info.ctorDefs.insert decl.fvarId (cName, args) }
          let (info, reaches) := go k info
          -- Constructor defs only feed their uses; mark constructor args as loopUses
          -- only if the constructed object itself escapes on a self-call-reaching path.
          let info :=
            if reaches && info.loopUses.contains decl.fvarId then
              args.foldl (fun i a => markUsesInArg a true i) info
            else info
          (info, reaches)
        else
          let (info, reaches) := go k info
          let info := markUsesInLetVal decl.value reaches info
          (info, reaches)
      | .fvar y args, _ =>
        if args.isEmpty then
          let info := { info with aliases := info.aliases.insert decl.fvarId y }
          go k info
        else
          let (info, reaches) := go k info
          let info := markUsesInLetVal decl.value reaches info
          (info, reaches)
      | .proj _ idx s, _ =>
        let rs := resolveAlias info.aliases s
        let info := { info with
          destructured := info.destructured.insert rs
          projOf := info.projOf.insert decl.fvarId (rs, idx)
        }
        go k info
      | .lit _, _ | .erased, _ =>
        go k info
    | .jp jpDecl k =>
      let (info, jpReaches) := go jpDecl.value { info with jpParams := info.jpParams.insert jpDecl.fvarId jpDecl.params }
      let info := if jpReaches then { info with jpReachesSelf := info.jpReachesSelf.insert jpDecl.fvarId } else info
      go k info
    | .fun _ k =>
      let (info, reaches) := go k { info with hasLocalFun := true }
      (info, reaches)
    | .cases cs =>
      let rs := resolveAlias info.aliases cs.discr
      let info := { info with destructured := info.destructured.insert rs }
      let (info, anyReaches) := cs.alts.foldl (init := (info, false)) fun (inf, accR) alt =>
        match alt with
        | .alt _ params altCode =>
          let inf := Id.run do
            let mut m := inf
            for h : i in [:params.size] do
              m := { m with caseChildOf := m.caseChildOf.insert params[i].fvarId (rs, i) }
            return m
          let (inf, r) := go altCode inf
          (inf, accR || r)
        | .default altCode =>
          let (inf, r) := go altCode inf
          (inf, accR || r)
      (info, anyReaches)
    | .jmp jpId args =>
      let reaches := info.jpReachesSelf.contains jpId
      let info := { info with jpCalls := info.jpCalls.insert jpId ((info.jpCalls.getD jpId #[]).push args) }
      let info := Id.run do
        let mut inf := info
        if reaches then
          for h : idx in [:args.size] do
            if let .fvar x := args[idx] then
              let rx := resolveAlias inf.aliases x
              inf := { inf with jpFlows := inf.jpFlows.insert rx ((inf.jpFlows.getD rx #[]).push (jpId, idx)) }
        return inf
      (info, reaches)
    | .return _ | .unreach _ => (info, false)

/-- Discover a maximal demand-driven shape for root `rootVar` of type `ty`, expanding only nodes
    that are destructured (`cases`/`proj`) and never used as whole objects on self-call paths. -/
private partial def discoverShape (info : BodyInfo) (childrenByParent : Std.HashMap (FVarId × Nat) (Array FVarId))
    (vars : Array FVarId) (ty : Expr) (depth : Nat) : CoreM FlatShape := do
  if depth == 0 then return .leaf ty
  if vars.any (fun v => info.loopUses.contains v) then return .leaf ty
  if !vars.any (fun v => info.destructured.contains v) then return .leaf ty
  let some (indName, ctorName, numParams, fieldTypes) ← expandTypeOnce? ty | return .leaf ty
  let mut fields : Array FlatShape := .emptyWithCapacity fieldTypes.size
  for h : i in [:fieldTypes.size] do
    let fTy := fieldTypes[i]
    if fTy.isErased then
      fields := fields.push (.leaf fTy)
    else
      let mut childVars : Array FVarId := #[]
      for v in vars do
        childVars := childVars ++ childrenByParent.getD (v, i) #[]
      let fShape ← discoverShape info childrenByParent childVars fTy (depth - 1)
      fields := fields.push fShape
  let sh := FlatShape.ctor indName ctorName numParams ty fields
  if sh.leafTypes.size > maxShapeLeaves then
    return .leaf ty
  return sh

private def buildChildrenMap (info : BodyInfo) : Std.HashMap (FVarId × Nat) (Array FVarId) := Id.run do
  let mut m : Std.HashMap (FVarId × Nat) (Array FVarId) := {}
  for (child, key) in info.caseChildOf do
    m := m.insert key ((m.getD key #[]).push child)
  for (child, key) in info.projOf do
    m := m.insert key ((m.getD key #[]).push child)
  return m

/-- Check whether `arg` at a self-call or jp-call can be unpacked to `shape` without allocating,
    returning `(ok, savedCtor)` where `savedCtor` is true if unpacking avoids a local `ctor`. -/
private partial def checkUnpackable (info : BodyInfo)
    (varShapes : Std.HashMap FVarId FlatShape) (arg : Arg .pure) (shape : FlatShape) : Bool × Bool :=
  match shape with
  | .leaf _ => (true, false)
  | .ctor _ ctorName numParams _ fieldShapes =>
    match arg with
    | .fvar x =>
      let rx := resolveAlias info.aliases x
      if let some vsh := varShapes[rx]? then
        if vsh == shape then (true, false) else (false, false)
      else if let some (cName, cArgs) := info.ctorDefs[rx]? then
        if cName == ctorName && cArgs.size == numParams + fieldShapes.size then
          Id.run do
            for h : i in [:fieldShapes.size] do
              let (ok, _) := checkUnpackable info varShapes cArgs[numParams + i]! fieldShapes[i]
              if !ok then return (false, false)
            return (true, true)
        else
          (false, false)
      else
        -- Passing an existing non-virtual value (e.g., from outer scope) can be unpacked via `cases` with 0 allocs.
        (true, false)
    | _ => (false, false)

private structure LoopPlan where
  origName : Name
  flatName : Name
  paramShapes : Array FlatShape
  jpParamShapes : Std.HashMap FVarId (Array FlatShape)
  deriving Inhabited

private partial def hasDirectSelfCall (fnName : Name) : Code .pure → Bool
  | .let decl k =>
    (match decl.value with | .const cName _ _ => cName == fnName | _ => false) ||
    hasDirectSelfCall fnName k
  | .jp jd k => hasDirectSelfCall fnName jd.value || hasDirectSelfCall fnName k
  | .fun _ k => hasDirectSelfCall fnName k
  | .cases cs => cs.alts.any fun
    | .alt _ _ b | .default b => hasDirectSelfCall fnName b
  | .jmp .. | .return .. | .unreach .. => false

/-- Analyze a local `mono` decl `decl` to determine if it is a self-tail-recursive loop with
    at least one flattenable product/struct parameter. -/
private def analyzeLoop? (decl : Decl .pure) : CoreM (Option LoopPlan) := do
  let .code body := decl.value | return none
  if decl.params.isEmpty || decl.name == `main then return none
  if !hasDirectSelfCall decl.name body then return none
  let env ← getEnv
  if isExtern env decl.name then return none
  let info := collectBodyInfo env decl.name body
  if !info.hasSelfTailCall || info.hasNonTailSelfUse || info.hasLocalFun then return none
  if info.selfCalls.any (fun args => args.size != decl.params.size) then return none

  let children := buildChildrenMap info
  let mut paramShapes : Array FlatShape := .emptyWithCapacity decl.params.size
  for p in decl.params do
    let sh ← discoverShape info children #[p.fvarId] p.type maxShapeDepth
    paramShapes := paramShapes.push sh
  if !paramShapes.any (·.isExpanded) then return none

  -- Propagate shapes to join-point params that flow into flattened loop/jp params
  -- (directly or as fields of constructors passed to them).
  let mut jpShapes : Std.HashMap FVarId (Array FlatShape) := {}
  for (jpId, jps) in info.jpParams do
    if info.jpReachesSelf.contains jpId then
      jpShapes := jpShapes.insert jpId (jps.map fun p => FlatShape.leaf p.type)

  for _ in [:8] do
    let mut flowShape : Std.HashMap FVarId FlatShape := {}
    for (v, slots) in info.selfFlows do
      for slot in slots do
        let sh := paramShapes[slot]!
        if sh.isExpanded then
          flowShape := flowShape.insert v sh
    for (v, dsts) in info.jpFlows do
      for (dstJp, dstIdx) in dsts do
        if let some dstArr := jpShapes[dstJp]? then
          if h2 : dstIdx < dstArr.size then
            let sh := dstArr[dstIdx]
            if sh.isExpanded then
              flowShape := flowShape.insert v sh
    for _ in [:maxShapeDepth] do
      let mut cChanged := false
      for (cv, (cName, cArgs)) in info.ctorDefs do
        if let some (.ctor _ ctorName numParams _ fshapes) := flowShape[cv]? then
          if cName == ctorName && cArgs.size == numParams + fshapes.size then
            for h : fi in [:fshapes.size] do
              if fshapes[fi].isExpanded then
                if let .fvar fv := cArgs[numParams + fi]! then
                  let rfv := resolveAlias info.aliases fv
                  if !flowShape.contains rfv then
                    flowShape := flowShape.insert rfv fshapes[fi]
                    cChanged := true
      if !cChanged then break
    let mut changed := false
    for (jpId, jps) in info.jpParams do
      if !info.jpReachesSelf.contains jpId then continue
      let cur := jpShapes.getD jpId #[]
      let mut next := cur
      let mut jpCh := false
      for h : idx in [:jps.size] do
        let p := jps[idx]
        if cur[idx]!.isExpanded then continue
        if info.loopUses.contains p.fvarId then continue
        if let some sh := flowShape[p.fvarId]? then
          if sh.isExpanded && sh.type == p.type then
            next := next.set! idx sh
            jpCh := true; changed := true
      if jpCh then
        jpShapes := jpShapes.insert jpId next
    if !changed then break

  -- Prune any shape that cannot be unpacked cleanly at every self-call / jp-call.
  let mut pruneConverged := false
  for _ in [:8] do
    let mut varShapes : Std.HashMap FVarId FlatShape := {}
    for h : i in [:decl.params.size] do
      if paramShapes[i]!.isExpanded then
        varShapes := varShapes.insert decl.params[i].fvarId paramShapes[i]!
    for (jpId, jps) in info.jpParams do
      if let some arr := jpShapes[jpId]? then
        for h : i in [:jps.size] do
          if arr[i]!.isExpanded then
            varShapes := varShapes.insert jps[i].fvarId arr[i]!
    let mut changed := false
    for h : i in [:decl.params.size] do
      if paramShapes[i]!.isExpanded then
        let ok := info.selfCalls.all fun args => (checkUnpackable info varShapes args[i]! paramShapes[i]!).1
        if !ok then
          paramShapes := paramShapes.set! i (.leaf decl.params[i].type)
          changed := true
    for (jpId, jps) in info.jpParams do
      if let some arr := jpShapes[jpId]? then
        let calls := info.jpCalls.getD jpId #[]
        let mut next := arr
        for h : i in [:jps.size] do
          if next[i]!.isExpanded then
            let ok := calls.all fun args =>
              args.size == jps.size && (checkUnpackable info varShapes args[i]! next[i]!).1
            if !ok then
              next := next.set! i (.leaf jps[i].type)
              changed := true
        if changed then
          jpShapes := jpShapes.insert jpId next
    -- If any expanded param/jp-param is passed into a non-expanded slot on a self-call-reaching
    -- edge, prune it back to leaf so flattening never forces an in-loop materialization.
    let mut badVars : FVarIdHashSet := {}
    for args in info.selfCalls do
      for h : i in [:decl.params.size] do
        if !paramShapes[i]!.isExpanded then
          if let .fvar x := args[i]! then
            badVars := badVars.insert (resolveAlias info.aliases x)
    for (jpId, jps) in info.jpParams do
      if !info.jpReachesSelf.contains jpId then continue
      let arr := jpShapes.getD jpId (jps.map fun p => FlatShape.leaf p.type)
      for args in info.jpCalls.getD jpId #[] do
        if args.size != jps.size then continue
        for h : i in [:jps.size] do
          if !arr[i]!.isExpanded then
            if let .fvar x := args[i]! then
              badVars := badVars.insert (resolveAlias info.aliases x)
    if !badVars.isEmpty then
      for h : i in [:decl.params.size] do
        if paramShapes[i]!.isExpanded && badVars.contains decl.params[i].fvarId then
          paramShapes := paramShapes.set! i (.leaf decl.params[i].type)
          changed := true
      for (jpId, jps) in info.jpParams do
        if let some arr := jpShapes[jpId]? then
          let mut next := arr
          let mut jpCh := false
          for h : i in [:jps.size] do
            if next[i]!.isExpanded && badVars.contains jps[i].fvarId then
              next := next.set! i (.leaf jps[i].type)
              jpCh := true; changed := true
          if jpCh then jpShapes := jpShapes.insert jpId next
    if !changed then
      pruneConverged := true
      break
  if !pruneConverged then return none

  if !paramShapes.any (·.isExpanded) then return none
  let totalFlat := paramShapes.foldl (init := 0) fun acc sh =>
    acc + match sh with | .leaf _ => 1 | .ctor .. => sh.leafTypes.size
  if totalFlat > maxFlatParams then return none

  -- Drop expanded jpShapes entries that have no expanded params.
  let mut prunedJpShapes : Std.HashMap FVarId (Array FlatShape) := {}
  for (jpId, arr) in jpShapes do
    if arr.any (·.isExpanded) then
      prunedJpShapes := prunedJpShapes.insert jpId arr

  return some {
    origName := decl.name
    flatName := decl.name ++ `_leap_flat
    paramShapes
    jpParamShapes := prunedJpShapes
  }

/-! ### LCNF `mono` rewriter -/

private inductive VirtualVal where
  | leaf (arg : Arg .pure)
  | ctor (ctorName : Name) (numParams : Nat) (ty : Expr) (fields : Array VirtualVal)
  deriving Inhabited

private structure RewriteState where
  venv : Std.HashMap FVarId VirtualVal := {}
  subst : Std.HashMap FVarId (Arg .pure) := {}
  ctorDefs : Std.HashMap FVarId (Name × Array (Arg .pure)) := {}
  ctorVFields : Std.HashMap FVarId (Name × Nat × Array VirtualVal) := {}
  jpShapes : Std.HashMap FVarId (Array FlatShape) := {}
  calledLoops : NameSet := {}

private abbrev RewriteM := StateRefT RewriteState CompilerM

private def substArg (subst : Std.HashMap FVarId (Arg .pure)) : Arg .pure → Arg .pure
  | .fvar x => subst.getD x (.fvar x)
  | a => a

private partial def mkFlatParamsForShape (baseName : Name) (sh : FlatShape) :
    CompilerM (Array (Param .pure) × VirtualVal) := do
  match sh with
  | .leaf ty =>
    if ty.isErased then
      return (#[], .leaf .erased)
    else
      let p ← mkAuxParam ty (borrow := false)
      return (#[p], .leaf (.fvar p.fvarId))
  | .ctor _ ctorName numParams ty fields =>
    let mut params : Array (Param .pure) := #[]
    let mut vfields : Array VirtualVal := .emptyWithCapacity fields.size
    for f in fields do
      let (ps, vv) ← mkFlatParamsForShape baseName f
      params := params ++ ps
      vfields := vfields.push vv
    return (params, .ctor ctorName numParams ty vfields)

private partial def materializeVal (vv : VirtualVal) (k : Arg .pure → RewriteM (Code .pure)) :
    RewriteM (Code .pure) := do
  match vv with
  | .leaf arg =>
    let s ← get
    k (substArg s.subst arg)
  | .ctor ctorName numParams ty fields =>
    go ctorName ty fields 0 (Array.replicate numParams .erased)
where
  go (ctorName : Name) (ty : Expr) (fields : Array VirtualVal) (idx : Nat) (acc : Array (Arg .pure)) :
      RewriteM (Code .pure) := do
    if h : idx < fields.size then
      materializeVal fields[idx] fun a => go ctorName ty fields (idx + 1) (acc.push a)
    else
      let decl ← mkAuxLetDecl (.const ctorName [] acc)
      let decl := { decl with type := ty }
      modifyLCtx fun lctx => lctx.addLetDecl decl
      return .let decl (← k (.fvar decl.fvarId))

private def materializeArg (arg : Arg .pure) (k : Arg .pure → RewriteM (Code .pure)) :
    RewriteM (Code .pure) := do
  let s ← get
  match arg with
  | .fvar x =>
    if let some vv := s.venv[x]? then
      materializeVal vv k
    else
      k (substArg s.subst arg)
  | a => k a

private def materializeArgs (args : Array (Arg .pure)) (k : Array (Arg .pure) → RewriteM (Code .pure)) :
    RewriteM (Code .pure) :=
  go 0 (.emptyWithCapacity args.size)
where
  go (i : Nat) (acc : Array (Arg .pure)) : RewriteM (Code .pure) := do
    if h : i < args.size then
      materializeArg args[i] fun a => go (i + 1) (acc.push a)
    else
      k acc

private partial def unpackArg (arg : Arg .pure) (sh : FlatShape) (resultType : Expr)
    (k : Array (Arg .pure) → RewriteM (Code .pure)) : RewriteM (Code .pure) := do
  match sh with
  | .leaf ty =>
    if ty.isErased then
      k #[]
    else
      materializeArg arg fun a => k #[a]
  | .ctor indName ctorName numParams _ fieldShapes =>
    let s ← get
    match arg with
    | .fvar x =>
      if let some (.ctor _ _ _ vfields) := s.venv[x]? then
        unpackVirtualFields vfields fieldShapes resultType 0 #[] k
      else
        let rx := match s.subst[x]? with | some (.fvar y) => y | _ => x
        if let some (cName, cNumParams, vfields) := s.ctorVFields[rx]? then
          if cName == ctorName && cNumParams == numParams && vfields.size == fieldShapes.size then
            unpackVirtualFields vfields fieldShapes resultType 0 #[] k
          else
            unpackViaCases rx indName ctorName fieldShapes resultType k
        else if let some (cName, cArgs) := s.ctorDefs[rx]? then
          if cName == ctorName && cArgs.size == numParams + fieldShapes.size then
            unpackArgList cArgs numParams fieldShapes resultType 0 #[] k
          else
            unpackViaCases rx indName ctorName fieldShapes resultType k
        else
          unpackViaCases rx indName ctorName fieldShapes resultType k
    | _ =>
      throwError "ExeFlatLoop: cannot unpack non-fvar argument into {ctorName}"
where
  unpackVirtualFields (vfields : Array VirtualVal) (fshapes : Array FlatShape) (resultType : Expr)
      (i : Nat) (acc : Array (Arg .pure)) (k : Array (Arg .pure) → RewriteM (Code .pure)) :
      RewriteM (Code .pure) := do
    if h : i < fshapes.size then
      match vfields[i]!, fshapes[i] with
      | vv, .leaf ty =>
        if ty.isErased then
          unpackVirtualFields vfields fshapes resultType (i + 1) acc k
        else
          materializeVal vv fun a => unpackVirtualFields vfields fshapes resultType (i + 1) (acc.push a) k
      | .ctor _ _ _ subV, .ctor _ _ _ _ subS =>
        unpackVirtualFields subV subS resultType 0 acc fun acc' =>
          unpackVirtualFields vfields fshapes resultType (i + 1) acc' k
      | .leaf a, sh =>
        unpackArg a sh resultType fun flat =>
          unpackVirtualFields vfields fshapes resultType (i + 1) (acc ++ flat) k
    else
      k acc

  unpackArgList (cArgs : Array (Arg .pure)) (offset : Nat) (fshapes : Array FlatShape) (resultType : Expr)
      (i : Nat) (acc : Array (Arg .pure)) (k : Array (Arg .pure) → RewriteM (Code .pure)) :
      RewriteM (Code .pure) := do
    if h : i < fshapes.size then
      unpackArg cArgs[offset + i]! fshapes[i] resultType fun flat =>
        unpackArgList cArgs offset fshapes resultType (i + 1) (acc ++ flat) k
    else
      k acc

  unpackViaCases (discr : FVarId) (indName ctorName : Name) (fshapes : Array FlatShape)
      (resultType : Expr) (k : Array (Arg .pure) → RewriteM (Code .pure)) : RewriteM (Code .pure) := do
    let mut cParams : Array (Param .pure) := .emptyWithCapacity fshapes.size
    for fs in fshapes do
      let p ← mkAuxParam fs.type (borrow := false)
      cParams := cParams.push p
    let cArgs := cParams.map (fun p => Arg.fvar p.fvarId)
    let altBody ← unpackArgList cArgs 0 fshapes resultType 0 #[] k
    return .cases (.mk indName resultType discr #[.alt ctorName cParams altBody])

private def unpackCallArgs (args : Array (Arg .pure)) (shapes : Array FlatShape) (resultType : Expr)
    (k : Array (Arg .pure) → RewriteM (Code .pure)) : RewriteM (Code .pure) :=
  go 0 #[]
where
  go (i : Nat) (acc : Array (Arg .pure)) : RewriteM (Code .pure) := do
    if h : i < shapes.size then
      match shapes[i] with
      | .leaf _ =>
        materializeArg args[i]! fun a => go (i + 1) (acc.push a)
      | .ctor .. =>
        unpackArg args[i]! shapes[i] resultType fun flat => go (i + 1) (acc ++ flat)
    else
      k acc

private def bindVirtualOrSubst (fvarId : FVarId) (vv : VirtualVal) : RewriteM Unit := do
  match vv with
  | .leaf a => modify fun s => { s with subst := s.subst.insert fvarId a }
  | .ctor .. => modify fun s => { s with venv := s.venv.insert fvarId vv }

private partial def rewriteCode (loops : NameMap LoopPlan) (selfRename? : Option (Name × Name))
    (retType : Expr) (code : Code .pure) : RewriteM (Code .pure) := do
  match code with
  | .let decl k =>
    match decl.value with
    | .const cName us args =>
      if let some plan := loops.find? cName then
        if args.size == plan.paramShapes.size then
          modify fun s => { s with calledLoops := s.calledLoops.insert cName }
          return ← unpackCallArgs args plan.paramShapes retType fun flatArgs => do
            let decl' ← decl.updateValue (.const plan.flatName [] flatArgs)
            let k' ← rewriteCode loops selfRename? retType k
            return .let decl' k'
      let cName' := match selfRename? with
        | some (oldN, newN) => if cName == oldN then newN else cName
        | none => cName
      let ctorVFields? ← do
        let env ← getEnv
        if let some (.ctorInfo ctorVal) := env.find? cName' then
          -- Only track single-constructor inductives so `rewriteCode` never folds a multi-arm `cases`.
          let isSingleCtor := match env.find? ctorVal.induct with
            | some (.inductInfo indVal) => indVal.ctors.length == 1
            | _ => false
          if isSingleCtor && args.size == ctorVal.numParams + ctorVal.numFields then
            let s ← get
            let mut vfields : Array VirtualVal := .emptyWithCapacity ctorVal.numFields
            for i in [ctorVal.numParams : args.size] do
              let a := args[i]!
              let vv := match a with
                | .fvar x =>
                  if let some v := s.venv[x]? then v
                  else .leaf (substArg s.subst a)
                | _ => .leaf a
              vfields := vfields.push vv
            pure (some (cName', ctorVal.numParams, vfields))
          else pure none
        else pure none
      materializeArgs args fun args' => do
        let decl' ← decl.updateValue (.const cName' us args')
        modify fun s => {
          s with
          ctorDefs := s.ctorDefs.insert decl'.fvarId (cName', args')
          ctorVFields := match ctorVFields? with
            | some vf => s.ctorVFields.insert decl'.fvarId vf
            | none => s.ctorVFields
        }
        let k' ← rewriteCode loops selfRename? retType k
        return .let decl' k'
    | .proj _ idx struct =>
      let s ← get
      if let some (.ctor _ _ _ vfields) := s.venv[struct]? then
        if h : idx < vfields.size then
          bindVirtualOrSubst decl.fvarId vfields[idx]
          return ← rewriteCode loops selfRename? retType k
      let rstruct := match s.subst[struct]? with | some (.fvar y) => y | _ => struct
      if let some (_, _, vfields) := s.ctorVFields[rstruct]? then
        if h : idx < vfields.size then
          bindVirtualOrSubst decl.fvarId vfields[idx]
          return ← rewriteCode loops selfRename? retType k
      materializeArg (.fvar struct) fun a => do
        let .fvar struct' := a | throwError "ExeFlatLoop: unexpected erased projection base"
        let decl' ← decl.updateValue (decl.value.updateProj! struct')
        let k' ← rewriteCode loops selfRename? retType k
        return .let decl' k'
    | .fvar y args =>
      let s ← get
      if args.isEmpty then
        if let some vv := s.venv[y]? then
          bindVirtualOrSubst decl.fvarId vv
          return ← rewriteCode loops selfRename? retType k
        if let some a := s.subst[y]? then
          modify fun s => { s with subst := s.subst.insert decl.fvarId a }
          return ← rewriteCode loops selfRename? retType k
        if let some vf := s.ctorVFields[y]? then
          modify fun s => { s with ctorVFields := s.ctorVFields.insert decl.fvarId vf }
      materializeArg (.fvar y) fun ya => do
        let .fvar y' := ya | throwError "ExeFlatLoop: unexpected erased fvar head"
        materializeArgs args fun args' => do
          let decl' ← decl.updateValue (.fvar y' args')
          let k' ← rewriteCode loops selfRename? retType k
          return .let decl' k'
    | .lit _ | .erased =>
      let k' ← rewriteCode loops selfRename? retType k
      return .let decl k'
  | .cases cs =>
    let s ← get
    let knownCtor? :=
      match s.venv[cs.discr]? with
      | some (.ctor ctorName _ _ vfields) => some (ctorName, vfields)
      | _ =>
        let rd := match s.subst[cs.discr]? with | some (.fvar y) => y | _ => cs.discr
        match s.ctorVFields[rd]? with
        | some (ctorName, _, vfields) => some (ctorName, vfields)
        | none => none
    if let some (ctorName, vfields) := knownCtor? then
      for alt in cs.alts do
        match alt with
        | .alt cName params altCode =>
          if cName == ctorName && params.size == vfields.size then
            let saved ← get
            for h : i in [:params.size] do
              bindVirtualOrSubst params[i].fvarId vfields[i]!
            let res ← rewriteCode loops selfRename? retType altCode
            let called := (← get).calledLoops
            set { saved with calledLoops := called }
            return res
        | .default altCode =>
          return ← rewriteCode loops selfRename? retType altCode
    materializeArg (.fvar cs.discr) fun da => do
      let .fvar discr' := da | throwError "ExeFlatLoop: erased cases discr"
      let alts' ← cs.alts.mapM fun alt => do
        let saved ← get
        let res ← match alt with
          | .alt cName params altCode =>
            pure <| .alt cName params (← rewriteCode loops selfRename? retType altCode)
          | .default altCode =>
            pure <| .default (← rewriteCode loops selfRename? retType altCode)
        let called := (← get).calledLoops
        set { saved with calledLoops := called }
        return res
      return .cases (.mk cs.typeName cs.resultType discr' alts')
  | .jp jpDecl k =>
    let s ← get
    if let some shapes := s.jpShapes[jpDecl.fvarId]? then
      if shapes.size == jpDecl.params.size then
        let saved ← get
        let mut newParams : Array (Param .pure) := #[]
        for h : i in [:jpDecl.params.size] do
          let p := jpDecl.params[i]
          match shapes[i]! with
          | .leaf _ => newParams := newParams.push p
          | sh =>
            let (ps, vv) ← mkFlatParamsForShape p.binderName sh
            newParams := newParams ++ ps
            bindVirtualOrSubst p.fvarId vv
        let some jpRet := peelReturnType jpDecl.type jpDecl.params.size
          | throwError "ExeFlatLoop: bad jp type"
        let newJpType ← mkForallParams newParams jpRet
        let newVal ← rewriteCode loops selfRename? jpRet jpDecl.value
        let called := (← get).calledLoops
        set { saved with calledLoops := called }
        let jpDecl' ← jpDecl.update newJpType newParams newVal
        let k' ← rewriteCode loops selfRename? retType k
        return .jp jpDecl' k'
    let saved ← get
    let some jpRet := peelReturnType jpDecl.type jpDecl.params.size
      | throwError "ExeFlatLoop: bad jp type"
    let newVal ← rewriteCode loops selfRename? jpRet jpDecl.value
    let called := (← get).calledLoops
    set { saved with calledLoops := called }
    let jpDecl' ← jpDecl.updateValue newVal
    let k' ← rewriteCode loops selfRename? retType k
    return .jp jpDecl' k'
  | .jmp jpId args =>
    let s ← get
    if let some shapes := s.jpShapes[jpId]? then
      if shapes.size == args.size then
        return ← unpackCallArgs args shapes retType fun flatArgs =>
          return .jmp jpId flatArgs
    materializeArgs args fun args' =>
      return .jmp jpId args'
  | .fun funDecl k =>
    let saved ← get
    let some fRet := peelReturnType funDecl.type funDecl.params.size
      | throwError "ExeFlatLoop: bad fun type"
    let newVal ← rewriteCode loops selfRename? fRet funDecl.value
    let called := (← get).calledLoops
    set { saved with calledLoops := called }
    let funDecl' ← funDecl.updateValue newVal
    let k' ← rewriteCode loops selfRename? retType k
    return .fun funDecl' k'
  | .return fvarId =>
    materializeArg (.fvar fvarId) fun a => do
      match a with
      | .fvar r => return .return r
      | .erased | .type _ =>
        let decl ← mkAuxLetDecl .erased
        return .let decl (.return decl.fvarId)
  | .unreach ty => return .unreach ty

private partial def collectJpIds : Code .pure → Array FVarId → Array FVarId
  | .let _ k, acc => collectJpIds k acc
  | .jp jd k, acc => collectJpIds k (collectJpIds jd.value (acc.push jd.fvarId))
  | .fun fd k, acc => collectJpIds k (collectJpIds fd.value acc)
  | .cases cs, acc => cs.alts.foldl (init := acc) fun a alt =>
    match alt with | .alt _ _ b | .default b => collectJpIds b a
  | .jmp .., acc | .return .., acc | .unreach .., acc => acc

private def buildFlatWorkerDecl (decl : Decl .pure) (plan : LoopPlan)
    (innerLoops : NameMap LoopPlan) : CompilerM (Decl .pure × NameSet) := do
  let .code origBody := decl.value | throwError "ExeFlatLoop: extern loop"
  let oldJpIds := collectJpIds origBody #[]
  let decl ← decl.internalize
  let .code body := decl.value | throwError "ExeFlatLoop: extern loop"
  let newJpIds := collectJpIds body #[]
  let mut remappedJpShapes : Std.HashMap FVarId (Array FlatShape) := {}
  for (oldId, newId) in Array.zip oldJpIds newJpIds do
    if let some sh := plan.jpParamShapes[oldId]? then
      remappedJpShapes := remappedJpShapes.insert newId sh
  let some retType := peelReturnType decl.type decl.params.size
    | throwError "ExeFlatLoop: bad loop type"
  let mut newParams : Array (Param .pure) := #[]
  let mut initState : RewriteState := { jpShapes := remappedJpShapes }
  for h : i in [:decl.params.size] do
    let p := decl.params[i]
    match plan.paramShapes[i]! with
    | .leaf _ => newParams := newParams.push p
    | sh =>
      let (ps, vv) ← mkFlatParamsForShape p.binderName sh
      newParams := newParams ++ ps
      match vv with
      | .leaf a => initState := { initState with subst := initState.subst.insert p.fvarId a }
      | .ctor .. => initState := { initState with venv := initState.venv.insert p.fvarId vv }
  let loops := innerLoops.insert plan.origName plan
  let (body', finalState) ← (rewriteCode loops none retType body).run initState
  let newType ← mkForallParams newParams retType
  let worker : Decl .pure := {
    name := plan.flatName
    levelParams := []
    type := newType
    params := newParams
    value := .code body'
    recursive := true
    inlineAttr? := none
    safe := decl.safe
  }
  let worker ← worker.elimDeadVars
  let worker ← worker.internalize
  return (worker, finalState.calledLoops.erase plan.origName)

private def buildRewrittenCallerDecl (decl : Decl .pure) (freshName : Name)
    (loops : NameMap LoopPlan) : CompilerM (Option (Decl .pure × NameSet)) := do
  let decl ← decl.internalize
  let .code body := decl.value | return none
  let some retType := peelReturnType decl.type decl.params.size | return none
  let (body', st) ← (rewriteCode loops (some (decl.name, freshName)) retType body).run {}
  if st.calledLoops.isEmpty then return none
  let caller : Decl .pure := {
    decl with
    name := freshName
    value := .code body'
  }
  let caller ← caller.elimDeadVars
  let caller ← caller.internalize
  return some (caller, st.calledLoops)

/-! ### Dynamic post-`saveMono` compilation and final-IR checks -/

private def runPostSaveMono (decl : Decl .pure)
    (pinOwned? : Option (Name × Array Bool) := none) : CompilerM (Array IR.Decl) := do
  let decl ← normalizeFVarIds decl
  let decl ← decl.internalize
  decl.saveMono
  withPhase .mono decl.check
  let manager ← getPassManager
  let some saveIdx := manager.monoPassesNoLambda.findIdx? (·.name == `saveMono)
    | throwError "ExeFlatLoop: saveMono pass not found"
  let postMono := manager.monoPassesNoLambda.extract (saveIdx + 1) manager.monoPassesNoLambda.size
  let mut state : (pu : Purity) × Array (Decl pu) := ⟨.pure, #[decl]⟩
  for pass in postMono do
    let decls ← withPhase pass.phase do
      state.fst.withAssertPurity pass.phase.toPurity fun h =>
        pass.run (h ▸ state.snd)
    state := ⟨_, decls⟩
  let impureDecls := state.fst.withAssertPurity .impure fun h => h ▸ state.snd
  let impureDecls ← withPhase .impure do
    let mut ds := impureDecls
    for pass in manager.impurePasses do
      let res ← withPhase pass.phase do
        Purity.impure.withAssertPurity pass.phase.toPurity fun h =>
          pass.run (h ▸ ds)
      ds := pass.phaseOut.toPurity.withAssertPurity .impure fun h => h ▸ res
      -- When flattening a loop lets `inferBorrow` infer a parameter of caller `P_fresh` as
      -- borrowed where stock `P` takes it owned (e.g. `n : Nat` no longer packed into `Range`),
      -- weaken `borrow := true -> false` before `explicitRc` so `P_exe` keeps stock `P`'s exact ABI.
      if pass.name == `inferBorrow then
        if let some (targetName, stockBorrows) := pinOwned? then
          ds ← ds.mapM fun d => do
            if d.name == targetName && d.params.size == stockBorrows.size then
              let mut ps := d.params
              let mut changed := false
              for i in [:d.params.size] do
                if !stockBorrows[i]! && ps[i]!.borrow then
                  let p' := { ps[i]! with borrow := false }
                  modifyLCtx fun lctx => lctx.addParam p'
                  ps := ps.set! i p'
                  changed := true
              if changed then
                let d' := { d with params := ps }
                d'.saveImpure
                return d'
            return d
    return ds
  let irDecls ← IR.toIR impureDecls
  IR.compile irDecls

private def renameFunInExpr (oldN newN : Name) (e : IR.Expr) : IR.Expr :=
  match e with
  | .fap c ys => if c == oldN then .fap newN ys else e
  | .pap c ys => if c == oldN then .pap newN ys else e
  | _ => e

private partial def renameFunInBody (oldN newN : Name) : IR.FnBody → IR.FnBody
  | .vdecl x ty e b => .vdecl x ty (renameFunInExpr oldN newN e) (renameFunInBody oldN newN b)
  | .jdecl j xs v b => .jdecl j xs (renameFunInBody oldN newN v) (renameFunInBody oldN newN b)
  | .set x i y b => .set x i y (renameFunInBody oldN newN b)
  | .setTag x c b => .setTag x c (renameFunInBody oldN newN b)
  | .uset x i y b => .uset x i y (renameFunInBody oldN newN b)
  | .sset x i o y t b => .sset x i o y t (renameFunInBody oldN newN b)
  | .inc x n c p b => .inc x n c p (renameFunInBody oldN newN b)
  | .dec x n c p b => .dec x n c p (renameFunInBody oldN newN b)
  | .del x b => .del x (renameFunInBody oldN newN b)
  | .case tid x xTy alts =>
    .case tid x xTy (alts.map fun
      | .ctor c b => .ctor c (renameFunInBody oldN newN b)
      | .default b => .default (renameFunInBody oldN newN b))
  | b => b

private def renameFunInDecl (oldN newN : Name) : IR.Decl → IR.Decl
  | .fdecl f xs ty b info =>
    .fdecl (if f == oldN then newN else f) xs ty (renameFunInBody oldN newN b) info
  | .extern f xs ty ext =>
    .extern (if f == oldN then newN else f) xs ty ext

private partial def irTypeEq : IR.IRType → IR.IRType → Bool
  | .float, .float | .uint8, .uint8 | .uint16, .uint16 | .uint32, .uint32
  | .uint64, .uint64 | .usize, .usize | .erased, .erased | .void, .void
  | .object, .object | .tobject, .tobject | .tagged, .tagged | .float32, .float32 => true
  | .struct a1 b1, .struct a2 b2 => a1 == a2 && b1.size == b2.size && (Array.zip b1 b2).all fun (x, y) => irTypeEq x y
  | .union a1 b1, .union a2 b2 => a1 == a2 && b1.size == b2.size && (Array.zip b1 b2).all fun (x, y) => irTypeEq x y
  | _, _ => false

private def abiMatches (a b : IR.Decl) : Bool :=
  match a, b with
  | .fdecl _ xs1 ty1 _ _, .fdecl _ xs2 ty2 _ _ =>
    xs1.size == xs2.size && irTypeEq ty1 ty2 &&
    (Array.zip xs1 xs2).all fun (p1, p2) => p1.borrow == p2.borrow && irTypeEq p1.ty p2.ty
  | _, _ => false

/-! ### Per-path final-IR allocation verification -/

/-- Direct heap allocation cost of an IR expression on 64-bit targets.
    `uint8`, `uint16`, and `uint32` box into tagged scalars (`lean_box_uint32`) with zero
    allocation; `uint64`, `usize`, `float`, and `float32` allocate.
    `countReuse = false` gives a sound lower bound for stock (assuming every `reuse` succeeds
    in-place); `countReuse = true` gives a sound upper bound for flat (assuming every `reuse`
    allocates). -/
private def exprAllocCost (countReuse : Bool) : IR.Expr → Nat
  | .ctor info _ => if info.isRef then 1 else 0
  | .box ty _ => match ty with | .uint8 | .uint16 | .uint32 => 0 | _ => 1
  | .pap _ _ => 1
  | .reuse _ info _ _ => if countReuse && info.isRef then 1 else 0
  | _ => 0

/-- Exact RC-tracked tree of freshly allocated exclusive heap constructors (`rc == 1` means
    `isShared` is provably `false` at runtime). Any escaping use invalidates the node and all
    its descendants so aliasing can never forge `rc == 1`. -/
private structure FreshNode where
  rc : Nat
  fields : Array (Option Nat)

private structure FreshStore where
  nodes : Array (Option FreshNode) := #[]
  varNode : Std.HashMap Nat Nat := {}

private partial def FreshStore.invalidateNode (fs : FreshStore) (nid : Nat) : FreshStore :=
  match fs.nodes[nid]? with
  | some (some node) =>
    let fs := { fs with nodes := fs.nodes.set! nid none }
    node.fields.foldl (init := fs) fun acc child? =>
      match child? with
      | some cid => acc.invalidateNode cid
      | none => acc
  | _ => fs

private def FreshStore.invalidateVar (fs : FreshStore) (v : Nat) : FreshStore :=
  match fs.varNode[v]? with
  | some nid => { (fs.invalidateNode nid) with varNode := fs.varNode.erase v }
  | none => fs

private def FreshStore.invalidateArg (fs : FreshStore) : IR.Arg → FreshStore
  | .var v => fs.invalidateVar v.idx
  | .erased => fs

private def FreshStore.invalidateArgs (fs : FreshStore) (ys : Array IR.Arg) : FreshStore :=
  ys.foldl FreshStore.invalidateArg fs

private def FreshStore.isExclusive (fs : FreshStore) (v : Nat) : Bool :=
  match fs.varNode[v]? with
  | some nid =>
    match fs.nodes[nid]? with
    | some (some node) => node.rc == 1
    | _ => false
  | none => false

private def FreshStore.allocCtor (fs : FreshStore) (x : Nat) (ys : Array IR.Arg) : FreshStore := Id.run do
  let mut fs := fs
  let mut fields : Array (Option Nat) := .emptyWithCapacity ys.size
  let mut usedChildren : Std.HashSet Nat := {}
  for a in ys do
    match a with
    | .var v =>
      match fs.varNode[v.idx]? with
      | some cid =>
        let ok := !usedChildren.contains cid &&
          match fs.nodes[cid]? with | some (some n) => n.rc == 1 | _ => false
        if ok then
          usedChildren := usedChildren.insert cid
          fields := fields.push (some cid)
        else
          fs := fs.invalidateNode cid
          fields := fields.push none
      | none => fields := fields.push none
    | .erased => fields := fields.push none
  let nid := fs.nodes.size
  return { fs with
    nodes := fs.nodes.push (some { rc := 1, fields })
    varNode := fs.varNode.insert x nid
  }

private def FreshStore.bindProj (fs : FreshStore) (x y i : Nat) : FreshStore :=
  let fs := { fs with varNode := fs.varNode.erase x }
  match fs.varNode[y]? with
  | some nid =>
    match fs.nodes[nid]? with
    | some (some node) =>
      match node.fields[i]? with
      | some (some cid) =>
        match fs.nodes[cid]? with
        | some (some _) => { fs with varNode := fs.varNode.insert x cid }
        | _ => fs
      | _ => fs
    | _ => fs
  | none => fs

private def FreshStore.incVar (fs : FreshStore) (v n : Nat) : FreshStore :=
  match fs.varNode[v]? with
  | some nid =>
    match fs.nodes[nid]? with
    | some (some node) =>
      { fs with nodes := fs.nodes.set! nid (some { node with rc := node.rc + n }) }
    | _ => fs
  | none => fs

private def FreshStore.decVar (fs : FreshStore) (v n : Nat) : FreshStore :=
  match fs.varNode[v]? with
  | some nid =>
    match fs.nodes[nid]? with
    | some (some node) =>
      if node.rc > n then
        { fs with nodes := fs.nodes.set! nid (some { node with rc := node.rc - n }) }
      else
        fs.invalidateNode nid
    | _ => fs
  | none => fs

private inductive FreshShape where
  | unknown
  | ctor (fields : Array FreshShape)
  deriving Inhabited

private partial def FreshShape.intersect : FreshShape → FreshShape → FreshShape
  | .ctor f1, .ctor f2 =>
    if f1.size == f2.size then .ctor ((Array.zip f1 f2).map fun (a, b) => a.intersect b)
    else .ctor #[]
  | _, _ => .unknown

private partial def FreshStore.extractShape (fs : FreshStore) (v : Nat) : FreshShape :=
  match fs.varNode[v]? with
  | some nid => go nid
  | none => .unknown
where
  go (nid : Nat) : FreshShape :=
    match fs.nodes[nid]? with
    | some (some node) =>
      if node.rc != 1 then .unknown
      else .ctor (node.fields.map fun | some cid => go cid | none => .unknown)
    | _ => .unknown

private partial def FreshStore.insertShape (fs : FreshStore) (x : Nat) (sh : FreshShape) : FreshStore :=
  match sh with
  | .unknown => { fs with varNode := fs.varNode.erase x }
  | .ctor _ =>
    let (fs', nid) := go fs sh
    { fs' with varNode := fs'.varNode.insert x nid }
where
  go (fs : FreshStore) : FreshShape → FreshStore × Nat
    | .ctor fshs => Id.run do
      let mut cur := fs
      let mut cids : Array (Option Nat) := .emptyWithCapacity fshs.size
      for fsh in fshs do
        match fsh with
        | .unknown => cids := cids.push none
        | .ctor _ =>
          let (cur', cid) := go cur fsh
          cur := cur'
          cids := cids.push (some cid)
      let nid := cur.nodes.size
      return ({ cur with nodes := cur.nodes.push (some { rc := 1, fields := cids }) }, nid)
    | .unknown => (fs, 0)

private structure SideState where
  jps : Std.HashMap IR.JoinPointId (Array IR.Param × IR.FnBody) := {}
  fapCallee : Std.HashMap Nat Name := {}
  sharedVars : Std.HashSet Nat := {}
  sharedVals : Std.HashMap Nat Bool := {}
  fresh : FreshStore := {}

/-- Compute the intersection `FreshShape` guaranteed to be returned on every non-self-recursive
    `.ret` path in `body` (e.g. a freshly allocated nested `Prod` tree). Bounded by `maxFreshSteps`
    steps (returning `.unknown` when exhausted) and memoizes join points entered with an empty
    `FreshStore` so long sequential `if` chains run in linear time. -/
private partial def computeReturnFreshShape (selfName : Name)
    (freshCalleeShapes : NameMap FreshShape) (body : IR.FnBody) : FreshShape :=
  let (res, _) := (go body {} {} 64).run (0, {})
  match res with
  | some sh => sh
  | none => .unknown
where
  maxFreshSteps : Nat := 4096

  combine : Option FreshShape → Option FreshShape → Option FreshShape
    | none, x | x, none => x
    | some a, some b => some (a.intersect b)

  go (b : IR.FnBody) (jps : Std.HashMap IR.JoinPointId (Array IR.Param × IR.FnBody))
      (fs : FreshStore) (fuel : Nat) :
      StateM (Nat × Std.HashMap IR.JoinPointId (Option FreshShape)) (Option FreshShape) := do
    let (steps, memo) ← get
    if steps >= maxFreshSteps then return some .unknown
    set (steps + 1, memo)
    match b with
    | .vdecl x _ e k =>
      match e with
      | .fap c ys =>
        if c == selfName then return none
        else
          let fs := fs.invalidateArgs ys
          let fs := match freshCalleeShapes.find? c with
            | some sh => fs.insertShape x.idx sh
            | none => { fs with varNode := fs.varNode.erase x.idx }
          go k jps fs fuel
      | .ctor info ys =>
        let fs := if info.isRef then fs.allocCtor x.idx ys else fs.invalidateArgs ys
        go k jps fs fuel
      | .reuse rx info _ ys =>
        let fs := fs.invalidateVar rx.idx
        let fs := if info.isRef then fs.allocCtor x.idx ys else fs.invalidateArgs ys
        go k jps fs fuel
      | .proj i y => go k jps (fs.bindProj x.idx y.idx i) fuel
      | .pap _ ys =>
        let fs := fs.invalidateArgs ys
        go k jps { fs with varNode := fs.varNode.erase x.idx } fuel
      | .ap fn ys =>
        let fs := (fs.invalidateArgs ys).invalidateVar fn.idx
        go k jps { fs with varNode := fs.varNode.erase x.idx } fuel
      | .uproj .. | .sproj .. | .unbox .. | .isShared .. | .reset .. | .lit .. | .box .. =>
        go k jps { fs with varNode := fs.varNode.erase x.idx } fuel
    | .jdecl j ps v k =>
      go k (jps.insert j (ps, v)) fs fuel
    | .inc x n _ _ k => go k jps (fs.incVar x.idx n) fuel
    | .dec x n _ _ k => go k jps (fs.decVar x.idx n) fuel
    | .del x k => go k jps (fs.invalidateVar x.idx) fuel
    | .set x _ y k => go k jps ((fs.invalidateVar x.idx).invalidateArg y) fuel
    | .setTag x _ k | .uset x _ _ k | .sset x _ _ _ _ k => go k jps (fs.invalidateVar x.idx) fuel
    | .case _ _ _ alts =>
      let mut acc : Option FreshShape := none
      for a in alts do
        let r ← go a.body jps fs fuel
        acc := combine acc r
        if let some .unknown := acc then
          return some .unknown
      return acc
    | .jmp j ys =>
      if fuel == 0 then return some .unknown
      match jps[j]? with
      | none => return some .unknown
      | some (ps, v) =>
        if ps.size != ys.size then return some .unknown
        if fs.varNode.isEmpty then
          if let some cached := (← get).2[j]? then
            return cached
          let r ← go v (jps.erase j) {} (fuel - 1)
          modify fun (s, m) => (s, m.insert j r)
          return r
        let fs' := Id.run do
          let mut cur := fs
          for h : i in [:ps.size] do
            let px := ps[i].x.idx
            cur := { cur with varNode := cur.varNode.erase px }
            if let .var y := ys[i]! then
              if let some nid := fs.varNode[y.idx]? then
                cur := { cur with varNode := cur.varNode.insert px nid }
          return cur
        go v (jps.erase j) fs' (fuel - 1)
    | .ret (.var r) => return some (fs.extractShape r.idx)
    | .ret .erased => return some .unknown
    | .unreachable => return none

private inductive AlignStop where
  | ret (acc : Nat)
  | selfCall (acc : Nat)
  | targetCall (callee : Name) (resVar : Nat) (cont : IR.FnBody) (st : SideState) (acc : Nat)
  | jmpStop (jp : IR.JoinPointId) (ys : Array IR.Arg) (st : SideState) (acc : Nat)
  | sharedSplit (varIdx : Nat) (alts : Array IR.Alt) (st : SideState) (acc : Nat)
  | branch (tid : Name) (varIdx : Nat) (alts : Array IR.Alt) (st : SideState) (acc : Nat)
  | unreach
  | bail
  deriving Inhabited

private partial def advanceSide (isFlat : Bool) (selfName? : Option Name) (targetCalls : NameSet)
    (fuel : Nat) (st : SideState) (body : IR.FnBody) (acc : Nat) : AlignStop :=
  match body with
  | .vdecl x _ e k =>
    match e with
    | .fap c ys =>
      if selfName? == some c then .selfCall acc
      else if targetCalls.contains c then
        let f := st.fresh.invalidateArgs ys
        let st' := { st with fresh := { f with varNode := f.varNode.erase x.idx } }
        .targetCall c x.idx k st' acc
      else
        let f := st.fresh.invalidateArgs ys
        let st' := { st with
          fapCallee := st.fapCallee.insert x.idx c
          fresh := { f with varNode := f.varNode.erase x.idx }
        }
        advanceSide isFlat selfName? targetCalls fuel st' k acc
    | .isShared y =>
      let st' :=
        if isFlat && st.fresh.isExclusive y.idx then
          { st with
            sharedVars := st.sharedVars.insert x.idx
            sharedVals := st.sharedVals.insert x.idx false
          }
        else
          { st with sharedVars := st.sharedVars.insert x.idx }
      advanceSide isFlat selfName? targetCalls fuel st' k acc
    | .ctor info ys =>
      let f := if info.isRef then st.fresh.allocCtor x.idx ys else st.fresh.invalidateArgs ys
      advanceSide isFlat selfName? targetCalls fuel { st with fresh := f } k (acc + exprAllocCost isFlat e)
    | .reuse rx info _ ys =>
      let f := st.fresh.invalidateVar rx.idx
      let f := if info.isRef then f.allocCtor x.idx ys else f.invalidateArgs ys
      advanceSide isFlat selfName? targetCalls fuel { st with fresh := f } k (acc + exprAllocCost isFlat e)
    | .proj i y =>
      advanceSide isFlat selfName? targetCalls fuel { st with fresh := st.fresh.bindProj x.idx y.idx i } k acc
    | .pap _ ys =>
      let f := st.fresh.invalidateArgs ys
      advanceSide isFlat selfName? targetCalls fuel { st with fresh := { f with varNode := f.varNode.erase x.idx } } k (acc + exprAllocCost isFlat e)
    | .ap fn ys =>
      let f := (st.fresh.invalidateArgs ys).invalidateVar fn.idx
      advanceSide isFlat selfName? targetCalls fuel { st with fresh := { f with varNode := f.varNode.erase x.idx } } k (acc + exprAllocCost isFlat e)
    | _ =>
      let f := { st.fresh with varNode := st.fresh.varNode.erase x.idx }
      advanceSide isFlat selfName? targetCalls fuel { st with fresh := f } k (acc + exprAllocCost isFlat e)
  | .jdecl j ps v k =>
    let st' := { st with jps := st.jps.insert j (ps, v) }
    advanceSide isFlat selfName? targetCalls fuel st' k acc
  | .jmp j ys =>
    if fuel == 0 then .bail
    else .jmpStop j ys st acc
  | .inc x n _ _ k =>
    advanceSide isFlat selfName? targetCalls fuel { st with fresh := st.fresh.incVar x.idx n } k acc
  | .dec x n _ _ k =>
    advanceSide isFlat selfName? targetCalls fuel { st with fresh := st.fresh.decVar x.idx n } k acc
  | .del x k =>
    advanceSide isFlat selfName? targetCalls fuel { st with fresh := st.fresh.invalidateVar x.idx } k acc
  | .set x _ y k =>
    advanceSide isFlat selfName? targetCalls fuel { st with fresh := (st.fresh.invalidateVar x.idx).invalidateArg y } k acc
  | .setTag x _ k | .uset x _ _ k | .sset x _ _ _ _ k =>
    advanceSide isFlat selfName? targetCalls fuel { st with fresh := st.fresh.invalidateVar x.idx } k acc
  | .case tid x _ alts =>
    if alts.size == 1 then
      advanceSide isFlat selfName? targetCalls fuel st alts[0]!.body acc
    else if st.sharedVars.contains x.idx then
      match st.sharedVals[x.idx]? with
      | some b =>
        let wantCidx := if b then 1 else 0
        let chosen? := alts.find? (fun | .ctor c _ => c.cidx == wantCidx | .default _ => false)
          |>.orElse fun () => alts.find? (fun | .default _ => true | _ => false)
        match chosen? with
        | some alt => advanceSide isFlat selfName? targetCalls fuel st alt.body acc
        | none => .bail
      | none => .sharedSplit x.idx alts st acc
    else
      .branch tid x.idx alts st acc
  | .ret _ => .ret acc
  | .unreachable => .unreach

private def altTag : IR.Alt → Option Nat
  | .ctor c _ => some c.cidx
  | .default _ => none

private def stepJmp (st : SideState) (j : IR.JoinPointId) (ys : Array IR.Arg) :
    Option (SideState × IR.FnBody) := do
  let (ps, v) ← st.jps[j]?
  if ps.size != ys.size then none
  let st' := Id.run do
    let mut s := st
    let mut f := st.fresh
    for h : i in [:ps.size] do
      let px := ps[i].x.idx
      s := { s with
        sharedVars := s.sharedVars.erase px
        sharedVals := s.sharedVals.erase px
        fapCallee := s.fapCallee.erase px
      }
      f := { f with varNode := f.varNode.erase px }
      if let .var y := ys[i]! then
        if st.sharedVars.contains y.idx then
          s := { s with sharedVars := s.sharedVars.insert px }
        if let some b := st.sharedVals[y.idx]? then
          s := { s with sharedVals := s.sharedVals.insert px b }
        if let some c := st.fapCallee[y.idx]? then
          s := { s with fapCallee := s.fapCallee.insert px c }
        if let some nid := st.fresh.varNode[y.idx]? then
          f := { f with varNode := f.varNode.insert px nid }
    return { s with fresh := f }
  return (st', v)

private structure JpProof where
  maxExitExcess : Nat
  sawBackEdge : Bool
  sawTargetCall : Bool

private def sortedSharedVals (m : Std.HashMap Nat Bool) : Array (Nat × Bool) :=
  let arr := m.toArray
  arr.qsort fun a b => a.1 < b.1

private structure AlignAcc where
  steps : Nat := 0
  maxExitExcess : Nat := 0
  sawBackEdge : Bool := false
  sawTargetCall : Bool := false
  /-- Join-point pairs `(sj, fj, sSharedVals, fSharedVals)` already proven safe with zero slack
      (`sCredit = 0, fDebt = 0`) and empty `fapCallee`/`freshVars` assumptions (prevents
      exponential blowup on diamond join-point chains even inside `expandResetReuse` arms). -/
  verifiedJps : Std.HashMap (Nat × Nat × Array (Nat × Bool) × Array (Nat × Bool)) JpProof := {}

/-- Branch-aligned per-path allocation verifier between stock IR `stockBody` and rewritten IR
    `flatBody`. The walk pairs the i-th multi-arm `case` on each side by type and arm tags: every
    stop must pair with one of the same kind on all paths, and the flat body can lose a `case` to
    `simpCase` but never gains a multi-arm `case` because `ctorVFields` is single-constructor only
    and `rewriteCode` adds only one-arm `cases`. `expandResetReuse` `isShared` splits are explored
    conservatively (stock split requires flat to stay within both the exclusive and shared stock
    arms; flat split requires both flat arms to stay within stock, unless the tested value is
    provably exclusive via `FreshStore`).
    - Worker mode (`selfNames? = some (stockSelf, flatSelf)`): proves `flat <= stock` on every
      back-edge path and returns `some maxExitExcess` where `maxExitExcess = max_π (flat(π) - stock(π))`
      over all aligned exit paths.
    - Caller mode (`selfNames? = none`): proves `flat + Σ extraExit <= stock` on every path and
      that at least one flattened call is reached; returns `some 0` on success. -/
private partial def verifyAligned (selfNames? : Option (Name × Name))
    (stockBody flatBody : IR.FnBody)
    (targetOrigs : NameSet)
    (extraExitByOrig : NameMap Nat)
    (flatNameByOrig : NameMap Name)
    (freshReturnShapes : NameMap FreshShape) : Option Nat :=
  let stockSelf? := selfNames?.map (·.1)
  let flatSelf? := selfNames?.map (·.2)
  let flatTargets := Id.run do
    let mut s : NameSet := {}
    for orig in targetOrigs do
      if let some fn := flatNameByOrig.find? orig then
        s := s.insert fn
    return s
  let (ok, acc) := (go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig
    freshReturnShapes {} stockBody 0 {} flatBody 0 64).run {}
  if !ok then none
  else match selfNames? with
    | some _ => if acc.sawBackEdge then some acc.maxExitExcess else none
    | none => if acc.sawTargetCall then some 0 else none
where
  maxAlignSteps : Nat := 4096

  go (stockSelf? flatSelf? : Option Name) (targetOrigs flatTargets : NameSet)
      (extraExitByOrig : NameMap Nat) (flatNameByOrig : NameMap Name) (freshReturnShapes : NameMap FreshShape)
      (sSt : SideState) (sBody : IR.FnBody) (sCredit : Nat)
      (fSt : SideState) (fBody : IR.FnBody) (fDebt : Nat) (fuel : Nat) : StateM AlignAcc Bool := do
    let st ← get
    if st.steps >= maxAlignSteps then return false
    set { st with steps := st.steps + 1 }
    let sStop := advanceSide false stockSelf? targetOrigs fuel sSt sBody sCredit
    let fStop := advanceSide true flatSelf? flatTargets fuel fSt fBody fDebt
    match sStop, fStop with
    | .jmpStop sj sys sSt' sC, .jmpStop fj fys fSt' fD =>
      let some (sSt2, sv) := stepJmp sSt' sj sys | return false
      let some (fSt2, fv) := stepJmp fSt' fj fys | return false
      if fD <= sC then
        let key := (sj.idx, fj.idx, sortedSharedVals sSt2.sharedVals, sortedSharedVals fSt2.sharedVals)
        if let some proof := (← get).verifiedJps[key]? then
          modify fun a => {
            a with
            maxExitExcess := max a.maxExitExcess proof.maxExitExcess
            sawBackEdge := a.sawBackEdge || proof.sawBackEdge
            sawTargetCall := a.sawTargetCall || proof.sawTargetCall
          }
          return true
        let sSharedSet := sSt2.sharedVals.fold (init := ({} : Std.HashSet Nat)) fun s k _ => s.insert k
        let fSharedSet := fSt2.sharedVals.fold (init := ({} : Std.HashSet Nat)) fun s k _ => s.insert k
        let sClean : SideState := {
          jps := sSt2.jps
          sharedVars := sSharedSet
          sharedVals := sSt2.sharedVals
        }
        let fClean : SideState := {
          jps := fSt2.jps
          sharedVars := fSharedSet
          sharedVals := fSt2.sharedVals
        }
        let before ← get
        let subInit : AlignAcc := { steps := before.steps, verifiedJps := before.verifiedJps }
        let (okSub, afterSub) := (go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
            sClean sv 0 fClean fv 0 (fuel - 1)).run subInit
        if okSub then
          let proof : JpProof := {
            maxExitExcess := afterSub.maxExitExcess
            sawBackEdge := afterSub.sawBackEdge
            sawTargetCall := afterSub.sawTargetCall
          }
          set ({
            steps := afterSub.steps
            maxExitExcess := max before.maxExitExcess proof.maxExitExcess
            sawBackEdge := before.sawBackEdge || proof.sawBackEdge
            sawTargetCall := before.sawTargetCall || proof.sawTargetCall
            verifiedJps := afterSub.verifiedJps.insert key proof
          } : AlignAcc)
          return true
        set { before with steps := afterSub.steps, verifiedJps := afterSub.verifiedJps }
        go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
          sSt2 sv sC fSt2 fv fD (fuel - 1)
      else
        go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
          sSt2 sv sC fSt2 fv fD (fuel - 1)
    | .jmpStop sj sys sSt' sC, _ =>
      let some (sSt2, sv) := stepJmp sSt' sj sys | return false
      go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
        sSt2 sv sC fSt fBody fDebt (fuel - 1)
    | _, .jmpStop fj fys fSt' fD =>
      let some (fSt2, fv) := stepJmp fSt' fj fys | return false
      go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
        sSt sBody sCredit fSt2 fv fD (fuel - 1)
    | .sharedSplit vx alts sSt' sC, _ =>
      for alt in alts do
        let sStArm := match alt with
          | .ctor c _ => { sSt' with sharedVals := sSt'.sharedVals.insert vx (c.cidx != 0) }
          | .default _ => sSt'
        if !(← go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
            sStArm alt.body sC fSt fBody fDebt fuel) then
          return false
      return true
    | _, .sharedSplit vx alts fSt' fD =>
      for alt in alts do
        let fStArm := match alt with
          | .ctor c _ => { fSt' with sharedVals := fSt'.sharedVals.insert vx (c.cidx != 0) }
          | .default _ => fSt'
        if !(← go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
            sSt sBody sCredit fStArm alt.body fD fuel) then
          return false
      return true
    | .ret sC, .ret fD =>
      match stockSelf? with
      | none => return fD <= sC
      | some _ =>
        modify fun a => { a with maxExitExcess := max a.maxExitExcess (fD - sC) }
        return true
    | .selfCall sC, .selfCall fD =>
      if fD <= sC then
        modify fun a => { a with sawBackEdge := true }
        return true
      else
        return false
    | .targetCall sc _ sk sSt' sC, .targetCall fc fx fk fSt' fD =>
      if flatNameByOrig.find? sc != some fc then return false
      let ex := extraExitByOrig.find? sc |>.getD 0
      let fSt'' := match freshReturnShapes.find? sc with
        | some sh => { fSt' with fresh := fSt'.fresh.insertShape fx sh }
        | none => fSt'
      modify fun a => { a with sawTargetCall := true }
      go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
        sSt' sk sC fSt'' fk (fD + ex) fuel
    | .branch sTid sx sAlts sSt' sC, .branch fTid fx fAlts fSt' fD =>
      if sTid != fTid || sAlts.size != fAlts.size then return false
      if sSt'.fapCallee[sx]? != fSt'.fapCallee[fx]? then return false
      for sAlt in sAlts do
        let tag := altTag sAlt
        let some fAlt := fAlts.find? (fun a => altTag a == tag) | return false
        if !(← go stockSelf? flatSelf? targetOrigs flatTargets extraExitByOrig flatNameByOrig freshReturnShapes
            sSt' sAlt.body sC fSt' fAlt.body fD fuel) then
          return false
      return true
    | .unreach, .unreach => return true
    | _, _ => return false

private partial def collectDirectCallees (code : Code .pure) : NameSet :=
  go code {}
where
  go (c : Code .pure) (acc : NameSet) : NameSet :=
    match c with
    | .let decl k =>
      let acc := match decl.value with | .const n _ _ => acc.insert n | _ => acc
      go k acc
    | .jp jd k | .fun jd k => go k (go jd.value acc)
    | .cases cs => cs.alts.foldl (init := acc) fun a alt =>
      match alt with | .alt _ _ b | .default b => go b a
    | .jmp _ _ | .return _ | .unreach _ => acc

private partial def irMentionsFun (target : Name) : IR.FnBody → Bool
  | .vdecl _ _ (.fap c _) k | .vdecl _ _ (.pap c _) k => c == target || irMentionsFun target k
  | .vdecl _ _ _ k | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => irMentionsFun target k
  | .jdecl _ _ v k => irMentionsFun target v || irMentionsFun target k
  | .case _ _ _ alts => alts.any fun a => irMentionsFun target a.body
  | .ret _ | .jmp _ _ | .unreachable => false

private def declMentionsFun (target : Name) : IR.Decl → Bool
  | .fdecl _ _ _ b _ => irMentionsFun target b
  | .extern .. => false

private partial def collectIrRefs (b : IR.FnBody) (acc : NameSet) : NameSet :=
  match b with
  | .vdecl _ _ (.fap c _) k | .vdecl _ _ (.pap c _) k => collectIrRefs k (acc.insert c)
  | .vdecl _ _ _ k | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => collectIrRefs k acc
  | .jdecl _ _ v k => collectIrRefs k (collectIrRefs v acc)
  | .case _ _ _ alts => alts.foldl (init := acc) fun a alt => collectIrRefs alt.body a
  | .ret _ | .jmp _ _ | .unreachable => acc

private def allFlatRefsDefined (decls : Array IR.Decl) : Bool := Id.run do
  let mut defined : NameSet := {}
  for d in decls do
    defined := defined.insert d.name
  for d in decls do
    if let .fdecl _ _ _ b _ := d then
      for r in collectIrRefs b {} do
        if (r.toString.splitOn "_leap_flat").length > 1 && !defined.contains r then
          return false
  return true

private structure CompiledWorker where
  plan : LoopPlan
  irDecls : Array IR.Decl
  extraExit : Nat
  returnFreshShape : FreshShape
  innerDeps : Array Name

/-- Compute alternate direct-LLVM IR declarations for loops flattened at pre-boxing LCNF `mono`.
    Returns `(origCallerName, replacementDecls)` pairs where `replacementDecls` places every
    new `_closed_*` and `L._leap_flat` worker directly before the rewritten `P_exe` decl.
    Leaves `env` completely unmodified (runs inside `withoutModifyingEnv`). -/
def computeExeFlatIrDecls (localMono : Array (Decl .pure)) (stockIrMap : IR.DeclMap) :
    CoreM (Array (Name × Array IR.Decl)) := do
  let env0 ← getEnv
  if localMono.isEmpty then return #[]
  let localMono := localMono.qsort fun a b => Name.quickLt a.name b.name

  -- Fast pre-filter: find candidate self-tail-recursive loops.
  let mut loopPlans : Array (Decl .pure × LoopPlan) := #[]
  for d in localMono do
    if let some plan ← analyzeLoop? d then
      loopPlans := loopPlans.push (d, plan)
  if loopPlans.isEmpty then return #[]

  -- Topological order of loops (inner loops before outer loops calling them).
  let mut calleesOf : NameMap NameSet := {}
  for (d, _) in loopPlans do
    if let .code body := d.value then
      calleesOf := calleesOf.insert d.name (collectDirectCallees body)
  let mut orderedLoops : Array (Decl .pure × LoopPlan) := #[]
  let mut placed : NameSet := {}
  for _ in [:loopPlans.size] do
    let mut progress := false
    for (d, plan) in loopPlans do
      if placed.contains d.name then continue
      let deps := calleesOf.find? d.name |>.getD {}
      let ready := !loopPlans.any fun (other, _) =>
        other.name != d.name && !placed.contains other.name && deps.contains other.name
      if ready then
        orderedLoops := orderedLoops.push (d, plan)
        placed := placed.insert d.name
        progress := true
    if !progress then
      for (d, plan) in loopPlans do
        if !placed.contains d.name then
          orderedLoops := orderedLoops.push (d, plan)
          placed := placed.insert d.name
      break

  let stockAuxCache := auxDeclCacheExt.getState env0
  let stockClosedCache := closedTermCacheExt.getState env0
  let resetSideCaches : CoreM Unit := modifyEnv fun env =>
    let env := auxDeclCacheExt.setState env stockAuxCache
    closedTermCacheExt.setState env stockClosedCache
  let origState ← get
  let res ← withoutModifyingEnv do
    -- Deterministic NGen for side-compilation.
    setNGen { namePrefix := `_leap_flat_uniq }
    let mut workers : NameMap CompiledWorker := {}
    let mut activePlans : NameMap LoopPlan := {}
    let mut extraExitByOrig : NameMap Nat := {}
    let mut flatNameByOrig : NameMap Name := {}
    let mut freshReturnShapes : NameMap FreshShape := {}
    let mut freshFlatShapes : NameMap FreshShape := {}

    -- Step 1: Compile each loop worker bottom-up inside this temporary env.
    for (loopDecl, plan) in orderedLoops do
      let some stockIrL := stockIrMap.find? loopDecl.name | continue
      let .fdecl _ _ _ stockLBody _ := stockIrL | continue
      let tryCompileWorker (innerPlans : NameMap LoopPlan) : CoreM (Option CompiledWorker) := do
        let envSaved ← getEnv
        try
          let (workerDecl, usedInner) ← CompilerM.run <| buildFlatWorkerDecl loopDecl plan innerPlans
          let irDecls ← CompilerM.run <| runPostSaveMono workerDecl
          let boxedName := plan.flatName ++ `_boxed
          let keepBoxed := irDecls.any fun d => d.name != boxedName && declMentionsFun boxedName d
          let irDecls := if keepBoxed then irDecls else irDecls.filter (·.name != boxedName)
          let some workerIr := irDecls.find? (·.name == plan.flatName) | do
            setEnv envSaved; pure none
          let .fdecl _ _ _ flatLBody _ := workerIr | do
            setEnv envSaved; pure none
          let some extraExit := verifyAligned (some (loopDecl.name, plan.flatName))
              stockLBody flatLBody usedInner extraExitByOrig flatNameByOrig freshReturnShapes | do
            setEnv envSaved; pure none
          let returnFreshShape := computeReturnFreshShape plan.flatName freshFlatShapes flatLBody
          -- Collect transitive inner worker deps in dependency order.
          let mut innerDeps : Array Name := #[]
          for inName in usedInner do
            if let some iw := workers.find? inName then
              for d in iw.innerDeps do
                if !innerDeps.contains d then innerDeps := innerDeps.push d
              if !innerDeps.contains inName then innerDeps := innerDeps.push inName
          -- Reset closed-term/aux-decl caches back to stock's `env0` so another worker or caller
          -- cannot reuse this worker's `_closed_*` / `_lam_*` aux decls (which are not emitted if
          -- this worker's callers are later declined).
          resetSideCaches
          pure (some ({ plan, irDecls, extraExit, returnFreshShape, innerDeps } : CompiledWorker))
        catch e =>
          setEnv envSaved
          match e with
          | .internal .. => throw e
          | .error .. => pure none
      let compiled? ← do
        match ← tryCompileWorker activePlans with
        | some cw => pure (some cw)
        | none =>
          if activePlans.isEmpty then pure none
          else tryCompileWorker {}
      if let some cw := compiled? then
        workers := workers.insert loopDecl.name cw
        activePlans := activePlans.insert loopDecl.name plan
        extraExitByOrig := extraExitByOrig.insert loopDecl.name cw.extraExit
        flatNameByOrig := flatNameByOrig.insert loopDecl.name plan.flatName
        match cw.returnFreshShape with
        | .ctor _ =>
          freshReturnShapes := freshReturnShapes.insert loopDecl.name cw.returnFreshShape
          freshFlatShapes := freshFlatShapes.insert plan.flatName cw.returnFreshShape
        | .unknown => pure ()

    if workers.isEmpty then return #[]

    -- Step 2: Rewrite and verify every caller P (in deterministic order) that calls an active loop.
    let mut results : Array (Name × Array IR.Decl) := #[]
    for callerDecl in localMono do
      if workers.contains callerDecl.name then continue
      let .code body := callerDecl.value | continue
      let callees := collectDirectCallees body
      if !callees.any (fun c => workers.contains c) then continue
      let some stockIrP := stockIrMap.find? callerDecl.name | continue
      let .fdecl _ _ _ stockPBody _ := stockIrP | continue
      let freshName := callerDecl.name ++ `_leap_flat_c
      let freshBoxed := freshName ++ `_boxed
      let origBoxed := callerDecl.name ++ `_boxed
      let stockBorrows := stockIrP.params.map (·.borrow)
      let envBeforeP ← getEnv
      let accepted? ← try
        let some (rewrittenP, calledLoops) ← CompilerM.run <|
          buildRewrittenCallerDecl callerDecl freshName activePlans
          | pure none
        let callerIrRaw ← CompilerM.run <| runPostSaveMono rewrittenP (some (freshName, stockBorrows))
        let callerIrRenamed := callerIrRaw.filterMap fun d =>
          if d.name == freshBoxed then none
          else
            let d := renameFunInDecl freshName callerDecl.name d
            let d := renameFunInDecl freshBoxed origBoxed d
            some d
        let some exeIrP := callerIrRenamed.find? (·.name == callerDecl.name) | pure none
        let .fdecl _ _ _ exePBody _ := exeIrP | pure none
        if !abiMatches stockIrP exeIrP then pure none
        else if (verifyAligned none stockPBody exePBody calledLoops extraExitByOrig flatNameByOrig freshReturnShapes).isNone then
          pure none
        else
          -- Order: [used workers & their closed terms..., caller's new closed terms..., exeIrP].
          let mut ordered : Array IR.Decl := #[]
          let mut seenWorker : NameSet := {}
          let pushWorker := fun (wName : Name) (acc : Array IR.Decl) (seen : NameSet) =>
            if seen.contains wName then (acc, seen)
            else match workers.find? wName with
              | none => (acc, seen)
              | some cw => (acc ++ cw.irDecls, seen.insert wName)
          let mut calledArr : Array Name := #[]
          for c in calledLoops do calledArr := calledArr.push c
          calledArr := calledArr.qsort Name.quickLt
          for c in calledArr do
            if let some cw := workers.find? c then
              for dep in cw.innerDeps do
                let (o, s) := pushWorker dep ordered seenWorker
                ordered := o; seenWorker := s
            let (o, s) := pushWorker c ordered seenWorker
            ordered := o; seenWorker := s
          for d in callerIrRenamed do
            if d.name != callerDecl.name then
              ordered := ordered.push d
          ordered := ordered.push exeIrP
          if allFlatRefsDefined ordered then
            pure (some (callerDecl.name, ordered))
          else
            pure none
      catch e =>
        setEnv envBeforeP
        match e with
        | .internal .. => throw e
        | .error .. => pure none
      -- Always roll back P_fresh's env additions so declined callers leak nothing and callers stay independent.
      setEnv envBeforeP
      if let some entry := accepted? then
        results := results.push entry
    return results
  -- Restore Core.State (ngen, messages, traceState) completely.
  set origState
  return res

/-- Compute flattened-loop IR overlays for the current module's local declarations. -/
def computeExeFlatIrCore : CoreM (Array (Name × Array IR.Decl)) := do
  let env0 ← getEnv
  let monoMap := monoExt.getState env0
  if monoMap.isEmpty then return #[]
  let mut localMono : Array (Decl .pure) := #[]
  for (_, d) in monoMap do
    localMono := localMono.push d
  computeExeFlatIrDecls localMono (IR.declMapExt.getState env0)

/-- Compute flattened-loop IR overlays for an imported module `modName` in the current environment. -/
def computeExeFlatIrForModule (modName : Name) : CoreM (Array (Name × Array IR.Decl)) := do
  let env0 ← getEnv
  let some modIdx := env0.getModuleIdx? modName | return #[]
  let localMono := monoExt.getModuleEntries env0 modIdx
  if localMono.isEmpty then return #[]
  let mut stockIrMap : IR.DeclMap := {}
  for d in localMono do
    if let some irDecl := IR.findEnvDecl env0 d.name then
      stockIrMap := stockIrMap.insert irDecl.name irDecl
  computeExeFlatIrDecls localMono stockIrMap

/-- Private-only overlay extension populated by standalone `LeapExeFlatLoop` invocations during
    direct-LLVM executable compilation: `(modName, #[(origCallerName, replacementDecls), ...])`. -/
initialize overlayExt :
    PersistentEnvExtension (Name × Array (Name × Array IR.Decl))
      (Name × Array (Name × Array IR.Decl))
      (Array (Name × Array (Name × Array IR.Decl))) ←
  registerPersistentEnvExtension {
    mkInitial := pure #[]
    addImportedFn := fun _ => pure #[]
    addEntryFn := fun s e => s.push e
    exportEntriesFnEx := fun _ s => { exported := #[], server := #[], «private» := s }
  }

/-- Compute and record flattened-loop IR overlays for imported modules `modNames` into `overlayExt`. -/
def recordModules (modNames : Array String) : CoreM Unit :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
    for m in modNames do
      let modName := m.toName
      let overlays ← computeExeFlatIrForModule modName
      if !overlays.isEmpty then
        modifyEnv fun env => overlayExt.addEntry env (modName, overlays)

/-- Entrypoint for testing `computeExeFlatIrCore` on a local module environment. -/
def computeExeFlatIr (env : Environment) (opts : Options) : IO (Array (Name × Array IR.Decl)) := do
  let ctx : Core.Context := {
    fileName := "<exe-flat-loop>"
    fileMap := default
    options := opts
    maxHeartbeats := 0
  }
  let st : Core.State := { env }
  match ← (computeExeFlatIrCore.run ctx st).toBaseIO with
  | .ok (res, _) => return res
  | .error e =>
    match e with
    | .internal .. => throw (IO.userError (← e.toMessageData.toString))
    | .error .. => return #[]

end Leap.ExeFlatLoop
