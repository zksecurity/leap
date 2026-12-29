module

public import Lean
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
  let layout ← try getCtorLayout ctorName catch _ => return none
  if !layout.ctorInfo.isRef then return none
  if layout.fieldInfo.any (fun f => f.spillDepth > 0) then return none
  let fieldTypes ← try
    let ctorBaseType ← getOtherDeclBaseType ctorName []
    let inst ← instantiateForall ctorBaseType args
    let raw := getParamTypes inst
    if raw.size != ctorVal.numFields then return none
    raw.mapM toMonoType
  catch _ =>
    return none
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
    if !changed then break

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
        if let some (.ctorInfo ctorVal) := (← getEnv).find? cName' then
          if args.size == ctorVal.numParams + ctorVal.numFields then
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

/-! ### Final-IR allocation bound (Fable Rule 8) -/

private def exprAllocCost (countReuse : Bool) : IR.Expr → Nat
  | .ctor info _ => if info.isRef then 1 else 0
  | .box ty _ => match ty with | .uint8 | .uint16 => 0 | _ => 1
  | .pap _ _ => 1
  | .reuse _ info _ _ => if countReuse && info.isRef then 1 else 0
  | _ => 0

private partial def totalIrAllocs (countReuse : Bool) : IR.FnBody → Nat
  | .vdecl _ _ e b => exprAllocCost countReuse e + totalIrAllocs countReuse b
  | .jdecl _ _ v b => totalIrAllocs countReuse v + totalIrAllocs countReuse b
  | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => totalIrAllocs countReuse b
  | .case _ _ _ alts => alts.foldl (init := 0) fun acc a => acc + totalIrAllocs countReuse a.body
  | .ret _ | .jmp _ _ | .unreachable => 0

/-- Maximum direct allocations along any self-recursive back-edge path from entry to a
    self-call `selfName` in `body`. Returns `none` if no back-edge path exists. -/
private partial def backEdgeMaxAllocs (selfName : Name) (countReuse : Bool) (body : IR.FnBody) : Option Nat :=
  go body {}
where
  combine (a b : Option Nat) : Option Nat :=
    match a, b with
    | none, x | x, none => x
    | some x, some y => some (max x y)

  go (b : IR.FnBody) (jps : Std.HashMap IR.JoinPointId (Option Nat)) : Option Nat :=
    match b with
    | .vdecl _ _ e k =>
      match e with
      | .fap c _ =>
        if c == selfName then some 0
        else go k jps
      | _ =>
        (go k jps).map (· + exprAllocCost countReuse e)
    | .jdecl j _ v k =>
      let jCost := go v jps
      go k (jps.insert j jCost)
    | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
    | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => go k jps
    | .case _ _ _ alts =>
      alts.foldl (init := none) fun acc a => combine acc (go a.body jps)
    | .jmp j _ => jps.getD j none
    | .ret _ | .unreachable => none

/-- Maximum (when `takeMax = true`) or minimum (`takeMax = false`) direct allocations along any
    non-self-recursive path from entry to `.ret` in `body`. Returns `none` if no exit path exists. -/
private partial def exitPathAllocs (selfName : Name) (takeMax : Bool) (body : IR.FnBody) : Option Nat :=
  go body {}
where
  combine (a b : Option Nat) : Option Nat :=
    match a, b with
    | none, x | x, none => x
    | some x, some y => some (if takeMax then max x y else min x y)

  go (b : IR.FnBody) (jps : Std.HashMap IR.JoinPointId (Option Nat)) : Option Nat :=
    match b with
    | .vdecl _ _ e k =>
      match e with
      | .fap c _ =>
        if c == selfName then none
        else go k jps
      | _ =>
        (go k jps).map (· + exprAllocCost takeMax e)
    | .jdecl j _ v k =>
      let jCost := go v jps
      go k (jps.insert j jCost)
    | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
    | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => go k jps
    | .case _ _ _ alts =>
      alts.foldl (init := none) fun acc a => combine acc (go a.body jps)
    | .jmp j _ => jps.getD j none
    | .ret _ => some 0
    | .unreachable => none

private def irVarId (x : IR.VarId) : Nat := x.idx

/-- Count value uses of every `IR.VarId` (excluding `inc`/`dec`/`del`) and collect `vdecl` exprs. -/
private partial def collectIrDefsAndUses (body : IR.FnBody) :
    Std.HashMap Nat IR.Expr × Std.HashMap Nat Nat :=
  go body {} {}
where
  bumpArg (uses : Std.HashMap Nat Nat) : IR.Arg → Std.HashMap Nat Nat
    | .var v => uses.insert (irVarId v) (uses.getD (irVarId v) 0 + 1)
    | .erased => uses

  bumpVar (uses : Std.HashMap Nat Nat) (v : IR.VarId) : Std.HashMap Nat Nat :=
    uses.insert (irVarId v) (uses.getD (irVarId v) 0 + 1)

  bumpExpr (uses : Std.HashMap Nat Nat) : IR.Expr → Std.HashMap Nat Nat
    | .ctor _ ys | .fap _ ys | .pap _ ys => ys.foldl bumpArg uses
    | .reuse x _ _ ys => ys.foldl bumpArg (bumpVar uses x)
    | .ap x ys => ys.foldl bumpArg (bumpVar uses x)
    | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x =>
      bumpVar uses x
    | .lit _ => uses

  go (b : IR.FnBody) (defs : Std.HashMap Nat IR.Expr) (uses : Std.HashMap Nat Nat) :
      Std.HashMap Nat IR.Expr × Std.HashMap Nat Nat :=
    match b with
    | .vdecl x _ e k => go k (defs.insert (irVarId x) e) (bumpExpr uses e)
    | .jdecl _ _ v k =>
      let (defs, uses) := go v defs uses
      go k defs uses
    | .set x _ y k => go k defs (bumpArg (bumpVar uses x) y)
    | .uset x _ y k | .sset x _ _ y _ k => go k defs (bumpVar (bumpVar uses x) y)
    | .setTag x _ k => go k defs (bumpVar uses x)
    | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => go k defs uses
    | .case _ x _ alts =>
      let uses := bumpVar uses x
      alts.foldl (init := (defs, uses)) fun (d, u) a => go a.body d u
    | .ret y => (defs, bumpArg uses y)
    | .jmp _ ys => (defs, ys.foldl bumpArg uses)
    | .unreachable => (defs, uses)

/-- Collect all calls `(callee, args)` in `body` whose `callee` is in `targets`. -/
private partial def collectTargetCalls (targets : NameSet) (body : IR.FnBody) :
    Array (Name × Array IR.Arg) :=
  go body #[]
where
  go (b : IR.FnBody) (acc : Array (Name × Array IR.Arg)) : Array (Name × Array IR.Arg) :=
    match b with
    | .vdecl _ _ (.fap c ys) k =>
      let acc := if targets.contains c then acc.push (c, ys) else acc
      go k acc
    | .vdecl _ _ _ k | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
    | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => go k acc
    | .jdecl _ _ v k => go k (go v acc)
    | .case _ _ _ alts => alts.foldl (init := acc) fun a alt => go alt.body a
    | .ret _ | .jmp _ _ | .unreachable => acc

/-- Count direct `.ctor`/`.box` allocations in the single-use tree feeding `args` (strictly
    ignoring any allocation with > 1 value use). -/
private partial def countSingleUseSaved (defs : Std.HashMap Nat IR.Expr)
    (uses : Std.HashMap Nat Nat) (args : Array IR.Arg) : Nat :=
  let (n, _) := args.foldl (init := (0, ({} : Std.HashSet Nat))) fun (acc, vis) a => visitArg a acc vis
  n
where
  visitArg (a : IR.Arg) (acc : Nat) (vis : Std.HashSet Nat) : Nat × Std.HashSet Nat :=
    match a with
    | .erased => (acc, vis)
    | .var v =>
      let id := irVarId v
      if vis.contains id || uses.getD id 0 != 1 then (acc, vis)
      else
        let vis := vis.insert id
        match defs[id]? with
        | some (.ctor info ys) =>
          let acc := acc + (if info.isRef then 1 else 0)
          ys.foldl (fun (a, s) y => visitArg y a s) (acc, vis)
        | some (.box ty inner) =>
          let cost := match ty with | .uint8 | .uint16 => 0 | _ => 1
          visitArg (.var inner) (acc + cost) vis
        | _ => (acc, vis)

/-- Verify on final IR that rewriting `stockP` to `exeP` never increases allocations on any
    0-iteration path (every rewritten call site saves at least `extraExit[callee]`, and the whole
    function's total allocation drop is at least the sum of `extraExit` across rewritten sites). -/
private def passesFinalIrAllocBound (stockP exeP : IR.Decl) (calledLoops : NameSet)
    (extraExitByOrig : NameMap Nat) (flatNameByOrig : NameMap Name) : Bool :=
  match stockP, exeP with
  | .fdecl _ _ _ stockBody _, .fdecl _ _ _ exeBody _ =>
    let (defs, uses) := collectIrDefsAndUses stockBody
    let stockCalls := collectTargetCalls calledLoops stockBody
    if stockCalls.isEmpty then false
    else Id.run do
      let mut neededTotal := 0
      for (callee, args) in stockCalls do
        let extra := extraExitByOrig.find? callee |>.getD 0
        if extra > 0 then
          let saved := countSingleUseSaved defs uses args
          if saved < extra then return false
        neededTotal := neededTotal + extra
      -- Verify exeP did not add hidden allocations (e.g. lost reset/reuse or extra boxes).
      let stockTot := totalIrAllocs false stockBody
      let exeTot := totalIrAllocs true exeBody
      if stockTot < exeTot + neededTotal then return false
      -- Also verify every rewritten flat call actually appeared in exeP.
      let mut flatTargets : NameSet := {}
      for orig in calledLoops do
        if let some fn := flatNameByOrig.find? orig then
          flatTargets := flatTargets.insert fn
      let exeCalls := collectTargetCalls flatTargets exeBody
      return !exeCalls.isEmpty
  | _, _ => false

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

private structure CompiledWorker where
  plan : LoopPlan
  irDecls : Array IR.Decl
  extraExit : Nat
  innerDeps : Array Name

/-- Compute alternate direct-LLVM IR declarations for loops flattened at pre-boxing LCNF `mono`.
    Returns `(origCallerName, replacementDecls)` pairs where `replacementDecls` places every
    new `_closed_*` and `L._leap_flat` worker directly before the rewritten `P_exe` decl.
    Leaves `env` completely unmodified (runs inside `withoutModifyingEnv`). -/
def computeExeFlatIrCore : CoreM (Array (Name × Array IR.Decl)) := do
  let env0 ← getEnv
  let monoMap := monoExt.getState env0
  if monoMap.isEmpty then return #[]

  -- Collect local mono decls sorted deterministically by name.
  let mut localMono : Array (Decl .pure) := #[]
  for (_, d) in monoMap do
    localMono := localMono.push d
  localMono := localMono.qsort fun a b => Name.quickLt a.name b.name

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

  let stockIrMap := IR.declMapExt.getState env0
  let origState ← get
  let res ← withoutModifyingEnv do
    -- Deterministic NGen for side-compilation.
    setNGen { namePrefix := `_leap_flat_uniq }
    let mut workers : NameMap CompiledWorker := {}
    let mut activePlans : NameMap LoopPlan := {}
    let mut extraExitByOrig : NameMap Nat := {}
    let mut flatNameByOrig : NameMap Name := {}

    -- Step 1: Compile each loop worker bottom-up inside this temporary env.
    for (loopDecl, plan) in orderedLoops do
      let some stockIrL := stockIrMap.find? loopDecl.name | continue
      let .fdecl _ _ _ stockLBody _ := stockIrL | continue
      let compiled? ← try
        let envSaved ← getEnv
        -- Only allow rewriting inner loop calls inside this outer worker if every call site
        -- in `stockLBody` already saves at least `extraExit` of the inner loop.
        let (stockLDefs, stockLUses) := collectIrDefsAndUses stockLBody
        let mut usableInner : NameMap LoopPlan := {}
        for (inName, inPlan) in activePlans do
          let ex := extraExitByOrig.find? inName |>.getD 0
          if ex == 0 then
            usableInner := usableInner.insert inName inPlan
          else
            let calls := collectTargetCalls (({} : NameSet).insert inName) stockLBody
            if !calls.isEmpty && calls.all (fun (_, ys) => countSingleUseSaved stockLDefs stockLUses ys >= ex) then
              usableInner := usableInner.insert inName inPlan
        let (workerDecl, usedInner) ← CompilerM.run <| buildFlatWorkerDecl loopDecl plan usableInner
        let irDecls ← CompilerM.run <| runPostSaveMono workerDecl
        let boxedName := plan.flatName ++ `_boxed
        let keepBoxed := irDecls.any fun d => d.name != boxedName && declMentionsFun boxedName d
        let irDecls := if keepBoxed then irDecls else irDecls.filter (·.name != boxedName)
        let some workerIr := irDecls.find? (·.name == plan.flatName) | do
          setEnv envSaved; pure none
        let .fdecl _ _ _ flatLBody _ := workerIr | do
          setEnv envSaved; pure none
        let flatLoopCtor := (backEdgeMaxAllocs plan.flatName false flatLBody).getD 0
        let stockLoopCtor := (backEdgeMaxAllocs loopDecl.name false stockLBody).getD 0
        let flatLoopAll := (backEdgeMaxAllocs plan.flatName true flatLBody).getD 0
        let stockLoopAll := (backEdgeMaxAllocs loopDecl.name true stockLBody).getD 0
        if flatLoopCtor > stockLoopCtor || flatLoopAll > stockLoopAll then
          setEnv envSaved; pure none
        else
          let flatMax := (exitPathAllocs plan.flatName true flatLBody).getD 0
          let flatMin := (exitPathAllocs plan.flatName false flatLBody).getD 0
          let stockMax := (exitPathAllocs loopDecl.name true stockLBody).getD 0
          let stockMin := (exitPathAllocs loopDecl.name false stockLBody).getD 0
          let extraExit := max (flatMax - stockMax) (flatMin - stockMin)
          -- Collect transitive inner worker deps in dependency order.
          let mut innerDeps : Array Name := #[]
          for inName in usedInner do
            if let some iw := workers.find? inName then
              for d in iw.innerDeps do
                if !innerDeps.contains d then innerDeps := innerDeps.push d
              if !innerDeps.contains inName then innerDeps := innerDeps.push inName
          pure (some ({ plan, irDecls, extraExit, innerDeps } : CompiledWorker))
      catch _ =>
        pure none
      if let some cw := compiled? then
        workers := workers.insert loopDecl.name cw
        activePlans := activePlans.insert loopDecl.name plan
        extraExitByOrig := extraExitByOrig.insert loopDecl.name cw.extraExit
        flatNameByOrig := flatNameByOrig.insert loopDecl.name plan.flatName

    if workers.isEmpty then return #[]

    -- Step 2: Rewrite and verify every caller P (in deterministic order) that calls an active loop.
    let mut results : Array (Name × Array IR.Decl) := #[]
    for callerDecl in localMono do
      if workers.contains callerDecl.name then continue
      let .code body := callerDecl.value | continue
      let callees := collectDirectCallees body
      if !callees.any (fun c => workers.contains c) then continue
      let some stockIrP := stockIrMap.find? callerDecl.name | continue
      if stockIrP.isExtern then continue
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
        if !abiMatches stockIrP exeIrP then pure none
        else if !passesFinalIrAllocBound stockIrP exeIrP calledLoops extraExitByOrig flatNameByOrig then pure none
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
          pure (some (callerDecl.name, ordered))
      catch _ =>
        pure none
      -- Always roll back P_fresh's env additions so declined callers leak nothing and callers stay independent.
      setEnv envBeforeP
      if let some entry := accepted? then
        results := results.push entry
    return results
  -- Restore Core.State (ngen, messages, traceState) completely.
  set origState
  return res

/-- File-build entrypoint invoked from `env::module_export` (never in LSP). -/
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
  | .error _ => return #[]

end Leap.ExeFlatLoop
