import Lean
import Kernel

open Lean

/-- Statement entry points and observers for M1 (public API + EndStatement observers). -/
def m1EntryPoints : List Name :=
  [ `Kernel.parse.Input.new
  , `Kernel.parse.Input.str_name
  , `Kernel.parse.Input.num_name
  , `Kernel.parse.Input.level
  , `Kernel.parse.Input.node
  , `Kernel.declaration.Input.declare
  , `Kernel.parse.Input.flush
  , `Kernel.storage.Map.get
  , `Kernel.verified_arena.Arena.try_get
  , `Kernel.nbe.Store.Insts.CoreDefaultDefault.default
  , `Kernel.check.check_declaration
  , `Kernel.check.check_typed
  , `Kernel.native.authorized
  ]

/-- Additional M2–M3 statement entry points (transactions + queries). -/
def m2m3EntryPoints : List Name :=
  [ `Kernel.parse.transaction.Input.checkpoint
  , `Kernel.parse.transaction.Input.commit_checkpoint
  , `Kernel.parse.transaction.Input.rollback
  , `Kernel.parse.transaction.Input.owns_checkpoint
  , `Kernel.parse.query.Input.infer_under
  , `Kernel.parse.query.Input.whnf_under
  , `Kernel.parse.query.Input.is_def_eq_under
  ]

/-- Index all `Kernel.*` closure invocation methods (`*.call_once`, `*.call_mut`, `*.call`)
by their enclosing closure type prefix, so callbacks passed to higher-order externals
(`catch_unwind`, `catch_worker`, `checkers.run`, `OnceLock.get_or_init`) are discovered
mechanically from the environment rather than hand-listed. -/
def buildClosureMethodIndex (env : Environment) : Std.HashMap String (Array Name) := Id.run do
  let mut idx : Std.HashMap String (Array Name) := {}
  for (n, _) in env.constants.map₁.toList do
    let s := n.toString
    if s.startsWith "Kernel." &&
        (s.endsWith ".call_once" || s.endsWith ".call_mut" || s.endsWith ".call") then
      match s.splitOn ".Insts." with
      | prefixStr :: _ :: _ =>
        let cur := idx.getD prefixStr #[]
        idx := idx.insert prefixStr (cur.push n)
      | _ => pure ()
  return idx

/-- Walk the elaborated Lean environment from `roots`, recording:
  - BFS parent map (`node -> Option parent`)
  - All direct dependency edges `(caller, callee)` for reachable constants.
When `followCallbacks = true`, reaching any closure type `T` also enqueues every
`T.Insts.*.call_{once,mut}` method present in the environment. -/
def walkEnv (env : Environment) (closureIdx : Std.HashMap String (Array Name))
    (roots : List Name) (followCallbacks : Bool) :
    Std.HashMap Name (Option Name) × Array (Name × Name) := Id.run do
  let mut parent : Std.HashMap Name (Option Name) := {}
  let mut edges : Array (Name × Name) := #[]
  let mut queue : Array Name := #[]
  for r in roots do
    if env.contains r && !parent.contains r then
      parent := parent.insert r none
      queue := queue.push r
  let mut head : Nat := 0
  while h : head < queue.size do
    let u := queue[head]
    head := head + 1
    if let some ci := env.find? u then
      let mut deps : NameSet := {}
      deps := ci.type.foldConsts deps (fun c s => s.insert c)
      if let some val := ci.value? (allowOpaque := true) then
        deps := val.foldConsts deps (fun c s => s.insert c)
      match ci with
      | .inductInfo ii =>
        for ctor in ii.ctors do
          deps := deps.insert ctor
      | _ => pure ()
      if followCallbacks then
        if let some methods := closureIdx[u.toString]? then
          for m in methods do
            deps := deps.insert m
      for d in deps do
        edges := edges.push (u, d)
        if !parent.contains d then
          parent := parent.insert d (some u)
          queue := queue.push d
  return (parent, edges)

def modNameOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.allImportedModuleNames[idx.toNat]!
  | none => .anonymous

def isTrackedExternal (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.axiomInfo _) =>
    n != `propext && n != `Classical.choice && n != `Quot.sound
  | some (.opaqueInfo _) => true
  | _ => (modNameOf env n).toString.startsWith "KernelModel."

def transitiveAxOps (env : Environment) (root : Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[root]
  visited := visited.insert root
  let mut res : Array Name := #[]
  let mut head : Nat := 0
  while h : head < queue.size do
    let u := queue[head]
    head := head + 1
    if let some ci := env.find? u then
      if u != root then
        match ci with
        | .axiomInfo _ =>
          if u != `propext && u != `Classical.choice && u != `Quot.sound then
            res := res.push u
        | .opaqueInfo _ =>
          res := res.push u
        | _ => pure ()
      let mut deps : NameSet := {}
      deps := ci.type.foldConsts deps (fun c s => s.insert c)
      if let some val := ci.value? (allowOpaque := true) then
        deps := val.foldConsts deps (fun c s => s.insert c)
      for d in deps do
        if !visited.contains d then
          visited := visited.insert d
          queue := queue.push d
  return res.qsort (fun a b => a.toString < b.toString)

def dumpClosure (env : Environment) (closureIdx : Std.HashMap String (Array Name))
    (label : String) (roots : List Name) (followCallbacks : Bool)
    (emitUses : Bool) : IO Unit := do
  let (parent, edges) := walkEnv env closureIdx roots followCallbacks
  let mut axioms : Array (Name × Name × String) := #[]
  let mut opaques : Array (Name × Name × String) := #[]
  let mut modelDefs : Array (Name × Name × String) := #[]
  for (n, pOpt) in parent.toList do
    if let some ci := env.find? n then
      let modName := modNameOf env n
      let modStr := modName.toString
      let via := match pOpt with | some p => p.toString | none => "<ROOT>"
      match ci with
      | .axiomInfo _ =>
        if n != `propext && n != `Classical.choice && n != `Quot.sound then
          axioms := axioms.push (n, modName, via)
      | .opaqueInfo _ =>
        opaques := opaques.push (n, modName, via)
      | _ =>
        if modStr.startsWith "KernelModel." then
          modelDefs := modelDefs.push (n, modName, via)
  let axiomsSorted := axioms.qsort (fun a b => a.1.toString < b.1.toString)
  let opaquesSorted := opaques.qsort (fun a b => a.1.toString < b.1.toString)
  let modelDefsSorted := modelDefs.qsort (fun a b => a.1.toString < b.1.toString)
  IO.println s!"=== {label}: total_consts={parent.size}, non_logical_axioms={axiomsSorted.size}, opaques={opaquesSorted.size}, kernelmodel_consts={modelDefsSorted.size} ==="
  IO.println "--- AXIOMS ---"
  for (n, m, via) in axiomsSorted do
    IO.println s!"AX\t{n}\t{m}\t{via}"
  IO.println "--- OPAQUES ---"
  for (n, m, via) in opaquesSorted do
    IO.println s!"OP\t{n}\t{m}\t{via}"
  IO.println "--- KERNELMODEL_CONSTS ---"
  for (n, m, via) in modelDefsSorted do
    let deps := transitiveAxOps env n
    let depStr := if deps.isEmpty then "axiom-free" else String.intercalate "," (deps.toList.map Name.toString)
    IO.println s!"KM\t{n}\t{m}\t{via}\t{depStr}"
  if emitUses then
    let mut uses : Array (String × String) := #[]
    for (u, d) in edges do
      if isTrackedExternal env d then
        uses := uses.push (d.toString, u.toString)
    let usesSorted := uses.qsort (fun a b => if a.1 == b.1 then a.2 < b.2 else a.1 < b.1)
    IO.println "--- USES ---"
    for (target, caller) in usesSorted do
      IO.println s!"USE\t{label}\t{target}\t{caller}"

#eval show MetaM Unit from do
  let env ← getEnv
  let closureIdx := buildClosureMethodIndex env
  dumpClosure env closureIdx "M1_PUBLIC" m1EntryPoints false true
  dumpClosure env closureIdx "M1_CALLBACKS" m1EntryPoints true true
  dumpClosure env closureIdx "M1_M3_CALLBACKS" (m1EntryPoints ++ m2m3EntryPoints) true true
