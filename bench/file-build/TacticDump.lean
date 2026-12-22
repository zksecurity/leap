/- Source tactic states from the stock frontend's InfoTrees, retaining the file's command prefix. -/
import Lean
open Lean Elab Frontend Parser

namespace Divergence

def nameJson (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

partial def hasAtom (s : Syntax) (value : String) : Bool :=
  s.isAtom && s.getAtomVal == value || s.getArgs.any (hasAtom · value)

partial def hasKind (s : Syntax) (kind : Name) : Bool :=
  s.getKind == kind || s.getArgs.any (hasKind · kind)

def localSyntax (s : Syntax) : Bool :=
  [`Lean.Parser.Command.macro_rules, `Lean.Parser.Command.macro, `Lean.Parser.Command.notation,
   `Lean.Parser.Command.mixfix, `Lean.Parser.Command.syntax, `Lean.Parser.Command.elab_rules,
   `Lean.Parser.Command.elab, `Mathlib.Notation3.notation3].contains s.getKind
  && hasAtom s "local"

def goals (ctx : ContextInfo) (mctx : MetavarContext) (gs : List MVarId) : IO String := do
  if gs.isEmpty then return "no goals"
  ctx.runMetaM {} do
    setMCtx mctx
    withOptions (fun opts => opts.setBool `pp.implementationDetailHyps true |>.setBool `pp.rawOnError true) do
      let msg := MessageData.withNamingContext { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
        (← addMessageContext (goalsToMessageData gs))
      return (← msg.toString).trimAscii.toString

partial def declarations (tree : InfoTree) : Array String := Id.run do
  match tree with
  | .context (.parentDeclCtx n) t => return #[n.toString] ++ declarations t
  | .context _ t => return declarations t
  | .node _ cs => return cs.toArray.flatMap declarations
  | .hole _ => return #[]

def dump (input : InputContext) (h : IO.FS.Handle) (tree : InfoTree) (baseDepth := 0)
    (ranges : Option (Std.HashSet (Nat × Nat)) := none) (syntaxListing := false) : IO Unit := do
  let depth ← IO.mkRef baseDepth
  tree.visitM' (preNode := fun _ _ _ => do depth.modify (· + 1); return true)
    (postNode := fun ctx info _ => do
    let nodeDepth ← depth.get
    depth.modify (· - 1)
    let .ofTacticInfo t := info | return
    let .original .. := t.stx.getHeadInfo | return
    let .node .. := t.stx | return
    let some range := t.stx.getRange? | return
    if range.start == range.stop then return
    if let some ranges := ranges then
      if !ranges.contains (range.start.byteIdx, range.stop.byteIdx) then return
    let before ← goals ctx t.mctxBefore t.goalsBefore
    let after ← goals ctx t.mctxAfter t.goalsAfter
    let kind := t.stx.getKind.toString
    let structural := ["null", "Lean.cdotTk", "Lean.Parser.Tactic.paren"].contains kind ||
      (kind.splitOn "tacticSeq").length > 1 || kind.endsWith "byTactic"
    let source := range.start.extract input.input range.stop
    let tactic ←
      if syntaxListing && !structural then
        ctx.runMetaM {} do
          return (← PrettyPrinter.ppCategory `tactic t.stx).pretty
      else
        pure <| if syntaxListing then (source.splitOn "\n").head! else source
    h.putStrLn <| Json.compress <| Json.mkObj [
      ("start", range.start.byteIdx), ("end", range.stop.byteIdx),
      ("line", (input.fileMap.toPosition range.start).line),
      ("kind", t.stx.getKind.toString), ("depth", nodeDepth),
      ("tactic", tactic),
      ("before", before), ("after", after),
      ("goalsBefore", t.goalsBefore.length), ("goalsAfter", t.goalsAfter.length)])

/-- A structural expression view: direct assignments expanded, beta-redexes and hygienic names retained. -/
partial def rawTerm (mctx : MetavarContext) (lctx : LocalContext) (e : Expr) (fuel : Nat := 12) : String :=
  if fuel == 0 then "…" else
  let child := fun e => rawTerm mctx lctx e (fuel - 1)
  match e with
  | .bvar i => s!"#{i}"
  | .fvar x => ((lctx.find? x).map (·.userName.toString)).getD x.name.toString
  | .mvar x => match mctx.getExprAssignmentCore? x with
    | some value => rawTerm mctx lctx value fuel
    | none => "?" ++ x.name.toString
  | .sort _ => "Sort"
  | .const n _ => n.toString
  | .app .. => "(" ++ rawTerm mctx lctx e.getAppFn fuel ++
      String.join (e.getAppArgs.toList.map fun a => " " ++ child a) ++ ")"
  | .lam n t b _ => s!"(fun {n} : {child t} => {child b})"
  | .forallE n t b bi =>
    let tag := match bi with | .default => "" | .implicit => "{}" | .strictImplicit => "⦃⦄" | .instImplicit => "[]"
    s!"({tag}({n}) : {child t}) → {child b}"
  | .letE n _ value body _ => s!"(let {n} := {child value}; {child body})"
  | .lit (.natVal n) => toString n
  | .lit (.strVal str) => (Json.str str).compress
  | .lit (.byteArrayVal bs) => s!"b{bs.toList}"
  | .proj _ i value => s!"{child value}.{i+1}"
  | .mdata _ value => rawTerm mctx lctx value fuel

partial def termShape (mctx : MetavarContext) (e : Expr) (fuel : Nat := 12) : String :=
  if fuel == 0 then "…" else
  let child := fun e => termShape mctx e (fuel - 1)
  match e with
  | .mvar x => match mctx.getExprAssignmentCore? x with
    | some v => termShape mctx v fuel | none => "?"
  | .bvar _ | .fvar _ => "_"
  | .sort _ => "Sort"
  | .const n _ => n.toString
  | .app f x => s!"(app {child f} {child x})"
  | .lam _ t b _ => s!"(lam {child t} {child b})"
  | .forallE _ t b _ => s!"(pi {child t} {child b})"
  | .letE _ t v b _ => s!"(let {child t} {child v} {child b})"
  | .proj _ i x => s!"(proj {i} {child x})"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => (Json.str s).compress
  | .lit (.byteArrayVal bs) => s!"b{bs.toList}"
  | .mdata _ x => termShape mctx x fuel

def dumpTerms (input : InputContext) (h : IO.FS.Handle) (tree : InfoTree) (baseDepth := 0) (syntaxListing := false)
    (ranges : Option (Std.HashSet (Nat × Nat)) := none) : IO Unit := do
  let depth ← IO.mkRef baseDepth
  tree.visitM' (preNode := fun _ _ _ => do depth.modify (· + 1); return true)
    (postNode := fun ctx info _ => do
    let nodeDepth ← depth.get
    depth.modify (· - 1)
    let .ofTermInfo t := info | return
    let .original .. := t.stx.getHeadInfo | return
    let some range := t.stx.getRange? | return
    if range.start == range.stop then return
    if let some ranges := ranges then
      if !ranges.contains (range.start.byteIdx, range.stop.byteIdx) then return
    let raw := fun e => rawTerm ctx.mctx t.lctx e 12
    let source := range.start.extract input.input range.stop
    let source := if syntaxListing then (source.splitOn "\n").head! else source
    let ty := if t.isBinder then
      match t.expr with
      | .fvar x => (t.lctx.find? x).map fun d => raw d.type
      | _ => none
      else none
    h.putStrLn <| Json.compress <| Json.mkObj [
      ("start", range.start.byteIdx), ("end", range.stop.byteIdx),
      ("line", (input.fileMap.toPosition range.start).line), ("kind", t.stx.getKind.toString),
      ("depth", nodeDepth), ("source", source),
      ("binder", toJson t.isBinder), ("expected", toJson (t.expectedType?.map raw)), ("value", raw t.expr), ("binderType", toJson ty),
      ("valueShape", termShape ctx.mctx t.expr), ("expectedShape", toJson (t.expectedType?.map (termShape ctx.mctx ·))),
      ("binderTypeShape", toJson (if t.isBinder then match t.expr with
        | .fvar x => (t.lctx.find? x).map fun d => termShape ctx.mctx d.type
        | _ => none else none))])

/-- TacticInfo contexts saved before a speculative tactic's state can be restored. -/
structure Observer where
  moduleOptions : Array (String × String) := #[]
  trees : IO.Ref (Array (Nat × InfoTree))
  depth : IO.Ref Nat
  originals : IO.Ref (NameMap Tactic.Tactic)
  doOriginals : IO.Ref (NameMap Do.DoElab)
  doTerms : IO.Ref (Array Json)
  input : InputContext

def watched (o : Observer) (decl : Name) (f : Tactic.Tactic) : Tactic.Tactic := fun stx => do
  let depth ← o.depth.get
  o.depth.set (depth + 1)
  let before ← getMCtx
  let goals ← Tactic.getUnsolvedGoals
  try
    f stx
  finally
    let info ← withReader (fun ctx => { ctx with elaborator := decl }) <|
      Tactic.mkTacticInfo before goals stx
    let ctx ← CommandContextInfo.save
    o.trees.modify (·.push (depth, .context (.commandCtx ctx) (.node info {})))
    o.depth.set depth

def watchedDo (o : Observer) (_decl : Name) (f : Do.DoElab) : Do.DoElab := fun stx cont => do
  let expr ← f stx cont
  if let some range := stx.raw.getRange? then
    let expected ← Do.mkMonadApp (← readThe Do.Context).doBlockResultType
    let mctx ← getMCtx
    let lctx ← getLCtx
    let raw := fun e => rawTerm mctx lctx e 32
    let row := Json.mkObj [
      ("start", range.start.byteIdx), ("end", range.stop.byteIdx),
      ("line", (o.input.fileMap.toPosition range.start).line), ("depth", 0),
      ("kind", stx.raw.getKind.toString), ("binder", false),
      ("source", range.start.extract o.input.input range.stop),
      ("expected", raw expected), ("value", raw expr), ("binderType", Json.null),
      ("valueShape", termShape mctx expr 12), ("expectedShape", termShape mctx expected 12)]
    o.doTerms.modify (·.push row)
  return expr

unsafe def instrumentAttribute {α : Type} (attr : KeyedDeclsAttribute α) (originalsRef : IO.Ref (NameMap α))
    (wrap : Name → α → α) (env : Environment) : IO Environment := do
  let state := attr.ext.getState env
  let mut table := {}
  let mut originals ← originalsRef.get
  for (key, entries) in state.table.toList do
    let mut wrapped := []
    for entry in entries do
      let original := (originals.find? entry.declName).getD entry.value
      originals := originals.insert entry.declName original
      wrapped := wrapped ++ [{ entry with value := wrap entry.declName original }]
    table := table.insert key wrapped
  originalsRef.set originals
  return attr.ext.modifyState env fun s => { s with table }

unsafe def instrument (o : Observer) (env : Environment) : IO Environment := do
  let env ← instrumentAttribute Tactic.tacticElabAttribute o.originals (watched o) env
  instrumentAttribute Do.doElemElabAttribute o.doOriginals (watchedDo o) env

unsafe def loop (input : InputContext) (selector : String) (h : IO.FS.Handle)
    (out : System.FilePath) (mod : Name) (scopes : Array Json) (observer : Observer) : FrontendM Unit := do
  updateCmdPos
  let state ← getCommandState
  let scope := state.scopes.head!
  let pmctx := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, ps, messages) := Parser.parseCommand input pmctx (← getParserState) state.messages
  setParserState ps
  setMessages messages
  if Parser.isTerminalCommand cmd then
    throw <| IO.userError s!"declaration or line not found: {selector}"
  let prefixEnv := state.env
  let commandIndex := state.auxDeclNGen.idx
  observer.trees.set #[]
  observer.doTerms.set #[]
  observer.depth.set 0
  let env ← instrument observer state.env
  modify fun s => { s with commandState.env := env }
  elabCommandAtFrontend cmd
  let state ← getCommandState
  let info := state.infoState.substituteLazy.get
  let names := (info.trees.toArray.flatMap declarations).toList.eraseDups.toArray
  let some range := cmd.getRange? | throw <| IO.userError "command has no source range"
  let first := (input.fileMap.toPosition range.start).line
  let last := (input.fileMap.toPosition range.stop).line
  let selected := match selector.toNat? with
    | some line => first ≤ line && line ≤ last
    | none => names.any (fun n => n == selector || n.endsWith ("." ++ selector))
  if selected then
    let prefixName := mod ++ `_divergencePrefix
    let prefixPath := out / "prefix" / (prefixName.toString.replace "." "/" ++ ".olean")
    IO.FS.createDirAll prefixPath.parent.get!
    writeModule (prefixEnv.setMainModule prefixName) prefixPath
    IO.FS.writeFile (out / "command.json") <| Json.compress <| Json.mkObj [
      ("start", range.start.byteIdx), ("end", range.stop.byteIdx), ("line", first),
      ("declarations", toJson names), ("scopes", Json.arr scopes), ("prefixModule", prefixName.toString),
      ("commandIndex", commandIndex), ("moduleOptions", toJson observer.moduleOptions),
      ("matchers", Json.arr <| (prefixEnv.constants.map₂.toArray.filterMap fun (n, _) =>
        if Meta.isMatcherCore prefixEnv n || (Meta.getSparseCasesOnInfoCore prefixEnv n).isSome then some n else none)
        |>.qsort Name.lt |>.map nameJson),
      ("auxLemmas", Json.arr <| (Meta.auxLemmasExt.getState prefixEnv).lemmas.toArray.map fun (key, (name, _)) =>
        Json.mkObj [("name", nameJson name), ("private", key.isPrivate), ("defeq", key.defeq)])]
    for tree in info.trees.toArray do dump input h tree
    for (depth, tree) in ← observer.trees.get do dump input h tree depth
    h.flush
    let terms ← IO.FS.Handle.mk (out / "stock-terms.jsonl") .write
    for tree in info.trees.toArray do dumpTerms input terms tree
    terms.flush
    let doTerms ← IO.FS.Handle.mk (out / "stock-do.jsonl") .write
    for row in ← observer.doTerms.get do doTerms.putStrLn row.compress
    doTerms.flush
    let messages := state.snapshotTasks.foldl (init := state.messages) fun messages task =>
      task.task.get.getAll.foldl (init := messages) fun messages snap => messages ++ snap.diagnostics.msgLog
    let texts ← messages.toList.mapM (·.toString)
    IO.FS.writeFile (out / "stock.messages") (String.intercalate "\n" texts)
  else
    if state.messages.hasErrors then
      let texts ← state.messages.toList.mapM (·.toString)
      throw <| IO.userError (String.intercalate "\n" texts)
    modify fun s => { s with commandState.infoState.trees := {}, commandState.snapshotTasks := #[] }
    let scopeKinds := [`Lean.Parser.Command.namespace, `Lean.Parser.Command.section,
      `Lean.Parser.Command.noncomputableSection, `Lean.Parser.Command.end,
      `Lean.Parser.Command.open, `Lean.Parser.Command.variable, `Lean.Parser.Command.universe,
      `Lean.Parser.Command.set_option, `Lean.Parser.Command.include, `Lean.Parser.Command.omit,
      `Lean.Parser.Command.public, `Lean.Parser.Command.meta]
    let scopes := if scopeKinds.contains cmd.getKind || localSyntax cmd ||
      (cmd.getKind == `Lean.Parser.Command.attribute && (hasAtom cmd "local" || hasKind cmd `Lean.Parser.Command.eraseAttr)) then
      scopes.push (Json.arr #[range.start.byteIdx, range.stop.byteIdx])
    -- A local instance's declaration is in the prefix; the target needs its attribute, which does not survive the
    -- module boundary: the command stands for `attribute [local instance] N` there.
    else if cmd.getKind == `Lean.Parser.Command.declaration && hasKind cmd `Lean.Parser.Command.instance &&
        hasAtom cmd "local" then
      let ns := state.scopes.head!.currNamespace
      let instances := (names.map String.toName).filter (Meta.isInstanceCore state.env)
      instances.foldl (init := scopes) fun scopes n =>
        let n := if ns.isPrefixOf n then n.replacePrefix ns .anonymous else n
        scopes.push (Json.arr #[range.start.byteIdx, range.stop.byteIdx, s!"attribute [local instance] {n}"])
    else scopes
    loop input selector h out mod scopes observer

unsafe def main (args : List String) : IO Unit := do
  let mod :: file :: selector :: out :: traces := args |
    throw <| IO.userError "usage: TacticDump.lean MODULE FILE DECLARATION_OR_LINE OUT"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let input := Parser.mkInputContext input file
  let lakeOptions : LeanOptions ← IO.ofExcept <| Json.parse (← IO.FS.readFile (System.FilePath.mk out / "lake-options.json")) >>= fromJson?
  let opts := lakeOptions.toOptions
  let (header, parserState, messages) ← Parser.parseHeader input
  let (env, messages) ← processHeader header opts messages input (mainModule := mod.toName)
  if messages.hasErrors then throw <| IO.userError "stock header import failed"
  let opts ← Language.Lean.reparseOptions opts
  let mut moduleOptions := #[]
  for (key, value) in opts do
    let literal := match value with
      | .ofString s => reprStr s
      | _ => toString value
    moduleOptions := moduleOptions.push (key.toString, literal)
  let opts := traces.foldl (fun opts trace => opts.setBool ("trace." ++ trace).toName true)
    ((Elab.async.setIfNotSet opts true).setBool `linter.all false)
  let commandState := { Command.mkState env messages opts with infoState.enabled := true }
  let h ← IO.FS.Handle.mk (out ++ "/stock.jsonl") .write
  let observer : Observer := {
    moduleOptions
    trees := ← IO.mkRef #[]
    depth := ← IO.mkRef 0
    originals := ← IO.mkRef {}
    doOriginals := ← IO.mkRef {}
    doTerms := ← IO.mkRef #[]
    input := input
  }
  discard <| (loop input selector h out mod.toName #[Json.arr #[0, parserState.pos.byteIdx]] observer).run { inputCtx := input }
    |>.run { commandState, parserState, cmdPos := parserState.pos }

end Divergence

unsafe def main := Divergence.main
