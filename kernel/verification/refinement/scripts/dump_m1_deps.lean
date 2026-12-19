import ReleaseAudit.Dependencies
import Kernel
import LeapRefinement.Fixpoint

open Lean Elab ReleaseAudit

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
  -- The work the checking pool runs: called only from the opaque pool.
  , `Kernel.parse.Work.run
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

def isLinkedModel (modName : Name) : Bool :=
  modName.toString.startsWith "KernelModel." || modName == `Kernel.TypesExternal || modName == `Kernel.FunsExternal

def isTrackedExternal (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.axiomInfo _) =>
    n != `propext && n != `Classical.choice && n != `Quot.sound
  | some (.opaqueInfo _) => true
  | _ => isLinkedModel (modNameOf env n)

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
  for root in roots do
    unless env.contains root do throw (IO.userError s!"missing inventory root {root}")
  let (parent, edges) := walkEnv env closureIdx roots followCallbacks
  if followCallbacks then
    if let .error message := checkNativeReferenceExclusion label parent then
      throw (IO.userError message)
    let some info ← IO.ofExcept <| Leap.Refinement.Fixpoint.lookupFixInfo env `Kernel.native.verify
      | throw (IO.userError "missing native verifier fixpoint")
    unless info.declNames.contains `Kernel.native.authorized &&
        parent.contains info.declNameNonRec &&
        edges.contains (info.declNameNonRec, `Kernel.native.Verifier.op) do
      throw (IO.userError s!"{label} does not reach the verifier's schema check through its mutual body")
    IO.println s!"EXCLUSION\t{label}\tKernel.native.reference\tKernel.native.Reference\t{info.declNameNonRec} -> Kernel.native.Verifier.op"
  let mut axioms : Array (Name × Name × String) := #[]
  let mut opaques : Array (Name × Name × String) := #[]
  let mut modelDefs : Array (Name × Name × String) := #[]
  for (n, pOpt) in parent.toList do
    if let some ci := env.find? n then
      let modName := modNameOf env n
      let via := match pOpt with | some p => p.toString | none => "<ROOT>"
      match ci with
      | .axiomInfo _ =>
        if n != `propext && n != `Classical.choice && n != `Quot.sound then
          axioms := axioms.push (n, modName, via)
      | .opaqueInfo _ =>
        opaques := opaques.push (n, modName, via)
      | _ =>
        if isLinkedModel modName then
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
