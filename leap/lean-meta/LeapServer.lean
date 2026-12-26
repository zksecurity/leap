/-
Leap LSP request adapter: wraps leap's per-command snapshots and frozen InfoTrees
as a stock `Lean.Server.FileWorker.EditableDocument` + `RequestContext` so stock's
hover, go-to-definition, plain goal, interactive goal, interactive diagnostics, and
RPC handlers run directly on `lean-rt`.
-/
import Lean.Linter.Deprecated
import Lean.Meta.CompletionName
import Lean.Server.CodeActions.UnknownIdentifier
import Lean.Server.FileWorker.RequestHandling
import Lean.Server.FileWorker.WidgetRequests
import Lean.Server.GoTo
import Lean.Server.References
import Lean.Server.Rpc.RequestHandling
import Lean.Widget.UserWidget

namespace LeapServer

open Lean
open Lean.Lsp
open Lean.Server
open Lean.Server.FileWorker
open Lean.Widget

/-- Global per-worker RPC sessions map (mirrors `FileWorker.WorkerState.rpcSessions`). -/
initialize rpcSessionsRef : IO.Ref (Std.TreeMap UInt64 (IO.Ref RpcSession)) ← IO.mkRef {}

/-- Cached `(CompletionItemKind, tags)` per declaration name so `whnf` runs only on matched items. -/
initialize declCompletionMetaRef :
    IO.Ref (Std.HashMap Name (CompletionItemKind × Array CompletionItemTag)) ← IO.mkRef {}

initialize phaseClockRef : IO.Ref Nat ← IO.mkRef 0

/-- `LEAP_LOG_STARTUP`: the wall time since the previous phase on stderr. -/
def phase (label : String) : IO Unit := do
  if (← IO.getEnv "LEAP_LOG_STARTUP").isSome then
    let now ← IO.monoMsNow
    let last ← phaseClockRef.swap now
    IO.eprintln s!"lsp phase {label}: {now - last} ms"

/-- Collect imported completion-blacklist names, deprecated names, and imported module names once per worker. -/
def importedCompletionSets (env : Environment) : Array Name × Array Name × Array Name := Id.run do
  let mut blacklisted : Array Name := #[]
  let mut deprecated : Array Name := #[]
  let modNames := env.header.moduleNames
  for i in [:modNames.size] do
    for n in Lean.Meta.completionBlackListExt.getModuleEntries env i do
      blacklisted := blacklisted.push n
    for (n, _) in Lean.Linter.deprecatedAttr.ext.getModuleEntries env i do
      deprecated := deprecated.push n
  return (blacklisted, deprecated, modNames)

@[extern "leap_fast_completion_begin"]
opaque fastCompletionBegin : BaseIO Unit

@[extern "leap_fast_completion_has_items"]
opaque fastCompletionHasItems : BaseIO Bool

@[extern "leap_fast_completion_push_items"]
opaque fastCompletionPushItems (items : @& Array (String × String × String)) :
    BaseIO Unit

@[extern "leap_fast_completion_push_id"]
opaque fastCompletionPushId (env : @& Environment) (cPos : @& Nat)
    (namespaces : @& Array (Name × Array Name)) (id : @& Name) (danglingDot : Bool) :
    BaseIO (Array Name × Array (Name × Name))

@[extern "leap_fast_completion_push_dot"]
opaque fastCompletionPushDot (env : @& Environment) (cPos : @& Nat) (typeNames : @& Array Name) :
    BaseIO (Array Name × Array Name)

@[extern "leap_fast_completion_push_dot_id"]
opaque fastCompletionPushDotId (env : @& Environment) (cPos : @& Nat)
    (typeNames : @& Array Name) (filter : @& String) :
    BaseIO (Array Name × Array Name)

@[extern "leap_fast_completion_finish"]
opaque fastCompletionFinish (uri : @& String) (line col : @& Nat) (isIncomplete : Bool)
    (resolvedKinds : @& Array (Name × UInt8)) : BaseIO String

/-- Per-command (or header) snapshot input supplied by leap's Rust file worker. -/
structure SnapInput where
  stx : Syntax
  endPos : Nat
  env : Environment
  infoTrees : Array Elab.InfoTree
  messages : Array Message := #[]
  reportMessages : Array Message := #[]

def mkSnapInput (stx : Syntax) (endPos : Nat) (env : Environment)
    (infoTrees : Array Elab.InfoTree) (messages : Array Message)
    (reportMessages : Array Message) : SnapInput :=
  { stx, endPos, env, infoTrees, messages, reportMessages }

def mkFileMap (src : String) : FileMap :=
  src.toFileMap

def msgToInteractiveDiag (text : FileMap) (msg : Message) (hasWidgets : Bool) : IO InteractiveDiagnostic :=
  Widget.msgToInteractiveDiagnostic text msg hasWidgets

def mkStickyDiag (text : FileMap) (msg : String) : InteractiveDiagnostic := {
  range := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
  fullRange? := some ⟨⟨0, 0⟩, text.utf8PosToLspPos text.source.rawEndPos⟩
  severity? := some .information
  message := .text msg
}

def parseInitParams (jsonStr : String) : IO InitializeParams := do
  match Json.parse jsonStr >>= fromJson? with
  | .ok p => return p
  | .error _ => return { capabilities := {} }

private def combineInfoTrees (fileMap : FileMap) (env : Environment) (stx : Syntax)
    (trees : Array Elab.InfoTree) : Elab.InfoTree :=
  let defaultCtx : Elab.CommandContextInfo := {
    env, cmdEnv? := some env, fileMap, mctx := {}, currNamespace := .anonymous, openDecls := [], options := {}, ngen := {}
  }
  if h : trees.size = 1 then
    match trees[0] with
    | .context (.commandCtx cc) t => Elab.InfoTree.context (.commandCtx { cc with env, cmdEnv? := some env }) t
    | t => Elab.InfoTree.context (.commandCtx defaultCtx) t
  else
    let cc := trees.findSome? (fun | .context (.commandCtx cc) _ => some { cc with env, cmdEnv? := some env } | _ => none) |>.getD defaultCtx
    let inner := Elab.InfoTree.node
      (Elab.Info.ofCommandInfo { elaborator := .anonymous, stx })
      (trees.foldl (init := .empty) (·.push ·))
    Elab.InfoTree.context (.commandCtx cc) inner

private def mkCmdState (env : Environment) (tree : Elab.InfoTree) (messages : MessageLog := {}) : Elab.Command.State :=
  { Elab.Command.mkState env messages with
    infoState := { enabled := true, trees := PersistentArray.empty.push tree } }

/-- Prebuilt per-command snapshot payload reused across incremental `buildDocument` calls. -/
structure PreparedCmdSnap where
  stx : Syntax
  endPos : Nat
  env : Environment
  elabSnap : Language.Lean.CommandElaboratingSnapshot

def prepareCmdSnap (fileMap : FileMap) (s : SnapInput) : IO PreparedCmdSnap := do
  let tree := combineInfoTrees fileMap s.env s.stx s.infoTrees
  let msgLog := s.messages.foldl (init := MessageLog.empty) (·.add ·)
  let cmdState := mkCmdState s.env tree msgLog
  let diagnostics ← Language.Snapshot.Diagnostics.ofMessageLog msgLog
  let leaf : Language.SnapshotLeaf := {
    desc := "command infoTree"
    diagnostics := .empty
    infoTree? := some tree
  }
  let resSnap : Language.Lean.CommandResultSnapshot := {
    desc := "command result"
    diagnostics
    cmdState
  }
  let reportChildren ←
    if s.reportMessages.isEmpty then pure #[]
    else do
      let reportMsgLog := s.reportMessages.foldl (init := MessageLog.empty) (·.add ·)
      let reportDiagnostics ← Language.Snapshot.Diagnostics.ofMessageLog reportMsgLog
      pure #[.finished none { element := { desc := "command report", diagnostics := reportDiagnostics }, children := #[] }]
  let elabSnap : Language.Lean.CommandElaboratingSnapshot := {
    desc := "command elab"
    diagnostics := .empty
    elabSnap := .finished none (Language.DynamicSnapshot.ofTyped (default : Language.SnapshotLeaf))
    resultSnap := .finished (some s.stx) resSnap
    infoTreeSnap := .finished (some s.stx) leaf
    reportSnap := .finished none { element := default, children := reportChildren }
  }
  return { stx := s.stx, endPos := s.endPos, env := s.env, elabSnap }

private def linkCmdSnap (p : PreparedCmdSnap)
    (next? : Option (Language.SnapshotTask Language.Lean.CommandParsedSnapshot)) :
    Language.Lean.CommandParsedSnapshot := {
  desc := "command parsed"
  diagnostics := .empty
  stx := p.stx
  parserState := { pos := ⟨p.endPos⟩, recovering := false }
  elabSnap := p.elabSnap
  nextCmdSnap? := next?
}

def buildDocument
    (uri : String)
    (mod : Name)
    (version : Nat)
    (text : FileMap)
    (header : SnapInput)
    (snaps : Array PreparedCmdSnap)
    (diags : Array InteractiveDiagnostic)
    (stickyDiags : Array InteractiveDiagnostic)
    (isComplete : Bool) : IO EditableDocument := do
  let docMeta : DocumentMeta := {
    uri
    mod
    version
    text
    dependencyBuildMode := .never
  }
  let headerTree := combineInfoTrees text header.env header.stx header.infoTrees
  let headerMsgLog := header.messages.foldl (init := MessageLog.empty) (·.add ·)
  let headerCmdState := mkCmdState header.env headerTree headerMsgLog
  let headerDiagnostics ← Language.Snapshot.Diagnostics.ofMessageLog headerMsgLog
  let firstCmd ←
    if isComplete then do
      let terminalSnap ← prepareCmdSnap text {
        stx := mkNode ``Parser.Command.eoi #[mkAtom ""]
        endPos := text.source.rawEndPos.byteIdx
        env := (snaps.back?.map (·.env)).getD header.env
        infoTrees := #[]
        messages := #[]
        reportMessages := #[]
      }
      pure <| snaps.foldr (init := linkCmdSnap terminalSnap none) fun p next =>
        linkCmdSnap p (some (.finished (some next.stx) next))
    else if h : snaps.size > 0 then
      let last := snaps[snaps.size - 1]
      pure <| snaps.pop.foldr (init := linkCmdSnap last none) fun p next =>
        linkCmdSnap p (some (.finished (some next.stx) next))
    else do
      let emptySnap ← prepareCmdSnap text {
        stx := .missing
        endPos := header.endPos
        env := header.env
        infoTrees := #[]
        messages := #[]
        reportMessages := #[]
      }
      pure <| linkCmdSnap emptySnap none
  let headerMetaLeaf : Language.SnapshotLeaf := {
    desc := "header meta"
    diagnostics := .empty
    infoTree? := some headerTree
  }
  let headerProcessed : Language.Lean.HeaderProcessedSnapshot := {
    desc := "header processed"
    diagnostics := headerDiagnostics
    metaSnap := .finished (some header.stx) headerMetaLeaf
    result? := some {
      cmdState := headerCmdState
      firstCmdSnap := .finished (some firstCmd.stx) firstCmd
    }
  }
  let initSnap : Language.Lean.InitialSnapshot := {
    desc := "header parsed"
    diagnostics := .empty
    metaSnap := .finished (some header.stx) headerMetaLeaf
    ictx := docMeta.mkInputContext
    stx := header.stx
    result? := some {
      parserState := { pos := ⟨header.endPos⟩, recovering := false }
      processedSnap := .finished (some header.stx) headerProcessed
    }
  }
  let stickyPArray := stickyDiags.foldl (init := PersistentArray.empty) (·.push ·)
  let stickyDiagsRef ← IO.mkRef stickyPArray
  let diagsPArray := diags.foldl (init := PersistentArray.empty) (·.push ·)
  let diagnosticsMutex ← Std.Mutex.new {
    stickyDiagsRef
    diags := diagsPArray
    isIncremental := false
    publishedDiagsAmount := diags.size
  }
  if !isComplete && snaps.isEmpty then
    -- Keep `cmdSnaps` at length 1 (header only) until the first command finishes so stateful
    -- `InlayHintState.oldFinishedSnaps` stays monotonic as commands complete.
    let headerSnap : Snapshots.Snapshot := {
      stx := header.stx
      mpState := { pos := ⟨header.endPos⟩, recovering := false }
      cmdState := headerCmdState
    }
    return {
      «meta» := docMeta
      initSnap
      cmdSnaps := .cons headerSnap .nil
      diagnosticsMutex
      reporter := .pure ()
    }
  return {
    «meta» := docMeta
    initSnap
    diagnosticsMutex
    reporter := .pure ()
  }

/-- Minimal metadata-only `EditableDocument` (no header or command snapshots) for handlers that
only read `doc.meta` (such as `FileWorker.handleInlayHintsDidChange`). -/
private def buildMetaDocument
    (uri : String) (mod : Name) (version : Nat) (text : FileMap) : IO EditableDocument := do
  let docMeta : DocumentMeta := { uri, mod, version, text, dependencyBuildMode := .never }
  let emptyLeaf : Language.SnapshotLeaf := { desc := "", diagnostics := .empty, infoTree? := none }
  let headerProcessed : Language.Lean.HeaderProcessedSnapshot := {
    desc := "header processed"
    diagnostics := .empty
    metaSnap := .finished none emptyLeaf
    result? := none
  }
  let initSnap : Language.Lean.InitialSnapshot := {
    desc := "header parsed"
    diagnostics := .empty
    metaSnap := .finished none emptyLeaf
    ictx := docMeta.mkInputContext
    stx := .missing
    result? := some {
      parserState := { pos := ⟨0⟩, recovering := false }
      processedSnap := .finished none headerProcessed
    }
  }
  let stickyDiagsRef ← IO.mkRef PersistentArray.empty
  let diagnosticsMutex ← Std.Mutex.new {
    stickyDiagsRef
    diags := PersistentArray.empty
    isIncremental := false
    publishedDiagsAmount := 0
  }
  return {
    «meta» := docMeta
    initSnap
    cmdSnaps := .nil
    diagnosticsMutex
    reporter := .pure ()
  }

private def expireRpcSessions : IO Unit := do
  let sessions ← rpcSessionsRef.get
  let mut alive := sessions
  for (id, seshRef) in sessions do
    if ← (← seshRef.get).hasExpired then
      alive := alive.erase id
  rpcSessionsRef.set alive

private def mkRequestContext (doc : EditableDocument) (initParams : InitializeParams) : IO RequestContext := do
  expireRpcSessions
  let rpcSessions ← rpcSessionsRef.get
  let cancelTk ← RequestCancellationToken.new
  let hLog ← IO.getStderr
  let emitter : ServerRequestEmitter := fun _ _ =>
    pure <| ServerTask.pure (.failure .methodNotFound "server requests unsupported")
  return {
    rpcSessions
    doc
    hLog
    initParams
    cancelTk
    serverRequestEmitter := emitter
  }

private def encodeOk (j : Json) : String :=
  (Json.mkObj [("ok", j)]).compress

private def encodeOkPartial (j : Json) (isComplete : Bool) : String :=
  (Json.mkObj [("ok", j), ("isComplete", toJson isComplete)]).compress

private def encodeErr (code : JsonRpc.ErrorCode) (message : String) : String :=
  (Json.mkObj [("error", Json.mkObj [("code", toJson code), ("message", toJson message)])]).compress

private def runRequestJson [ToJson α] (doc : EditableDocument) (initParams : InitializeParams)
    (act : RequestM (RequestTask α)) : IO String := do
  let rc ← mkRequestContext doc initParams
  match ← (act.run rc).toBaseIO with
  | .error e => return encodeErr e.code e.message
  | .ok task =>
    match task.get with
    | .error e => return encodeErr e.code e.message
    | .ok val => return encodeOk (toJson val)

private def runDirectJson [ToJson α] (doc : EditableDocument) (initParams : InitializeParams)
    (act : RequestM α) : IO String := do
  let rc ← mkRequestContext doc initParams
  match ← (act.run rc).toBaseIO with
  | .error e => return encodeErr e.code e.message
  | .ok val => return encodeOk (toJson val)

private def parseJsonParam [FromJson α] (paramsJson : String) : Except RequestError α :=
  match Json.parse paramsJson with
  | .error e => .error (.invalidParams s!"Invalid JSON: {e}")
  | .ok j => Server.parseRequestParams α j

def rpcConnect (newId : UInt64) (initParams : InitializeParams) : IO String := do
  expireRpcSessions
  let wireFormat := initParams.capabilities.rpcWireFormat
  let newSesh : RpcSession := {
    objects := { wireFormat }
    expireTime := (← IO.monoMsNow) + RpcSession.keepAliveTimeMs
  }
  let newSeshRef ← IO.mkRef newSesh
  rpcSessionsRef.modify (·.insert newId newSeshRef)
  let resp : Lsp.RpcConnected := { sessionId := newId }
  return encodeOk (toJson resp)

def rpcKeepAlive (paramsJson : String) : IO Unit := do
  let .ok (p : Lsp.RpcKeepAliveParams) := parseJsonParam paramsJson | return
  if let some seshRef := (← rpcSessionsRef.get).get? p.sessionId then
    seshRef.modify (·.keptAlive (← IO.monoMsNow))

def rpcRelease (paramsJson : String) : IO Unit := do
  let .ok (p : Lsp.RpcReleaseParams) := parseJsonParam paramsJson | return
  if let some seshRef := (← rpcSessionsRef.get).get? p.sessionId then
    let monoMsNow ← IO.monoMsNow
    let wireFormat ← seshRef.modifyGet fun st =>
      (st.objects.wireFormat, st.keptAlive monoMsNow)
    for ref in p.refs do
      if let .ok ptr := ref.getObjVal? wireFormat.refFieldName >>= fromJson? then
        seshRef.modify fun st =>
          let (_, objects) := rpcReleaseRef ⟨ptr⟩ |>.run st.objects
          { st with objects }

def handleHover (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := HoverParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleHover p)

def handleDefinition (doc : EditableDocument) (initParams : InitializeParams) (kind : Nat) (paramsJson : String) : IO String := do
  let goToKind : GoToKind := match kind with
    | 0 => .declaration
    | 2 => .type
    | _ => .definition
  match parseJsonParam (α := TextDocumentPositionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    runRequestJson doc initParams (FileWorker.handleDefinition goToKind p)

def handlePlainGoal (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := PlainGoalParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handlePlainGoal p)

def handlePlainTermGoal (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := PlainTermGoalParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handlePlainTermGoal p)

private def handleGetInteractiveDiagnostics (doc : EditableDocument) (params : GetInteractiveDiagnosticsParams) :
    IO (Array InteractiveDiagnostic) := do
  let allDiags ← doc.collectCurrentDiagnostics
  return PersistentArray.toArray <| allDiags.filter fun diag =>
    let r := diag.fullRange
    let diagStartLine := r.start.line
    let diagEndLine :=
      if r.end.character == 0 then r.end.line else r.end.line + 1
    params.lineRange?.all fun ⟨s, e⟩ =>
      s ≤ diagStartLine ∧ diagStartLine < e ∨
      diagStartLine ≤ s ∧ s < diagEndLine

def handleRpcCall (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := Lsp.RpcCallParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    expireRpcSessions
    if p.method == `Lean.Widget.getInteractiveDiagnostics then
      let some seshRef := (← rpcSessionsRef.get).get? p.sessionId
        | return encodeErr .rpcNeedsReconnect "Outdated RPC session"
      let monoMsNow ← IO.monoMsNow
      seshRef.modify (·.keptAlive monoMsNow)
      match Server.parseRequestParams GetInteractiveDiagnosticsParams p.params with
      | .error e => return encodeErr e.code e.message
      | .ok diagParams =>
        let resp ← handleGetInteractiveDiagnostics doc diagParams
        let encoded ← seshRef.modifyGet fun st =>
          rpcEncode resp st.objects |>.map (·) ({ st with objects := · })
        return encodeOk encoded
    else
      runRequestJson doc initParams (Server.handleRpcCall p)

section FastCompletion

open Lean.Server.Completion
open Lean.Meta

private def cachedDeclMeta (declName : Name) (c : ConstantInfo) :
    MetaM (CompletionItemKind × Array CompletionItemTag) := do
  let cache ← declCompletionMetaRef.get
  if let some entry := cache[declName]? then
    return entry
  let kind ← getCompletionKindForDecl c
  let tags ← getCompletionTagsForDecl declName
  declCompletionMetaRef.modify (·.insert declName (kind, tags))
  return (kind, tags)

private def mkResolvableItem (uri : DocumentUri) (pos : Lsp.Position) (cPos : Nat)
    (label : String) (id? : Option CompletionIdentifier := none)
    (kind? : Option CompletionItemKind := none)
    (tags? : Option (Array CompletionItemTag) := none)
    (detail? : Option String := none) : ResolvableCompletionItem :=
  let data : ResolvableCompletionItemData := { uri, pos, cPos? := cPos, id? }
  { label, kind?, tags?, detail?, data? := some data }

private def normPrivateName? (declName : Name) : MetaM (Option Name) := do
  match privateToUserName? declName with
  | none => return some declName
  | some userName =>
    if mkPrivateName (← getEnv) userName == declName then
      return some userName
    else
      return none

private def matchAtomicName (id : Name) (declName : Name) (danglingDot : Bool) : Bool :=
  if danglingDot then
    false
  else
    match id, declName with
    | .str .anonymous s₁, .str .anonymous s₂ => s₁.charactersIn s₂
    | _, _ => false

private def matchDeclName? (ns : Name) (id : Name) (danglingDot : Bool) (declName : Name) :
    MetaM (Option Name) := do
  let some declName ← normPrivateName? declName | return none
  if !ns.isPrefixOf declName then return none
  let declName := declName.replacePrefix ns .anonymous
  if danglingDot then
    if id.isPrefixOf declName then
      let declName := declName.replacePrefix id .anonymous
      if declName.isAtomic && !declName.isAnonymous then
        return some declName
  else if let (.str p₁ s₁, .str p₂ s₂) := (id, declName) then
    if p₁ == p₂ then
      if s₁.charactersIn s₂ then
        return some (.mkSimple s₂)
    else if p₁.isAnonymous then
      if s₁.charactersIn s₂ then
        return some declName
  return none

private partial def truncateId (id : Name) (newLen : Nat) : Name :=
  (go id).1
where
  go : Name → Name × Nat
  | .anonymous => (.anonymous, 0)
  | .num p k => (.num p k, 0)
  | .str p s =>
    let (p', len) := go p
    if len + 1 >= newLen then
      (p', len)
    else
      let optDot := if p.isAnonymous then 0 else 1
      let len' := len + optDot + s.length
      if len' ≤ newLen then
        (.str p s, len')
      else
        (Name.mkStr p (String.Pos.Raw.extract s 0 ⟨newLen - optDot - len⟩), newLen)

private def collectSearchNamespaces (ctx : Elab.ContextInfo) : Array (Name × Array Name) := Id.run do
  let mut out : Array (Name × Array Name) := #[]
  let mut ns := ctx.currNamespace
  while !ns.isAnonymous do
    match ns with
    | .str p _ =>
      out := out.push (ns, #[])
      ns := p
    | _ => break
  for openDecl in ctx.openDecls do
    if let .simple ons exs := openDecl then
      out := out.push (ons, exs.toArray)
  out := out.push (.anonymous, #[])
  return out

private def bestLabelLocal? (namespaces : Array (Name × Array Name))
    (declName : Name) (id : Name) (danglingDot : Bool) : MetaM (Option Name) := do
  let mut best : Option Name := none
  for (ns, exs) in namespaces do
    if exs.contains declName then continue
    if let some label ← matchDeclName? ns id danglingDot declName then
      best := match best with
        | none => some label
        | some b => if label.isSuffixOf b then some label else some b
  return best

private partial def isDefEqToAppOfFast (e : Expr) (declName : Name) : MetaM Bool := do
  let isConstOf := match e.getAppFn with
    | .const name .. => (privateToUserName? name).getD name == declName
    | _ => false
  if isConstOf then return true
  let some e ← unfoldDefinitionGuarded? e | return false
  isDefEqToAppOfFast e declName

private def isDotCompletionMethodFast (typeName : Name) (info : ConstantInfo) : MetaM Bool :=
  forallTelescopeReducing info.type fun xs _ => do
    for x in xs do
      let localDecl ← x.fvarId!.getDecl
      let type := localDecl.type.consumeMData
      if ← isDefEqToAppOfFast type typeName then
        return true
    return false

private partial def isDotIdCompletionMethodFast (typeNames : Array Name) (info : ConstantInfo) : MetaM Bool :=
  visit info.type
where
  matchesType (n : Name) : Bool :=
    let un := (privateToUserName? n).getD n
    typeNames.any fun t => (privateToUserName? t).getD t == un
  visit (type : Expr) : MetaM Bool := do
    let type ← try whnfCoreUnfoldingAnnotations type catch _ => pure type
    if type.isForall then
      forallTelescope type fun _ type => visit type
    else
      let type ← instantiateMVars type
      let .const typeName _ := type.getAppFn | return false
      if matchesType typeName then
        return true
      else if let some type' ← unfoldDefinitionGuarded? type then
        visit type'
      else
        return false

private def encodeExtraItems (items : Array ResolvableCompletionItem) :
    Array (String × String × String) :=
  items.map fun item =>
    let editKey := match item.textEdit? with
      | some e => (toJson e).compress
      | none => ""
    (item.label, editKey, (toJson item).compress)

private def resolveUnknownKinds (env : Environment) (names : Array Name) :
    MetaM (Array (Name × UInt8)) := do
  let mut out : Array (Name × UInt8) := Array.mkEmpty names.size
  for declName in names do
    if let some c := env.find? declName then
      let kind ← getCompletionKindForDecl c
      out := out.push (declName, (kind.ctorIdx + 1).toUInt8)
    else
      -- `255` (`KIND_SKIP`) tells `fastCompletionFinish` to drop declarations `env.find?` cannot resolve.
      out := out.push (declName, 255)
  return out

private def fastIdCompletion
    (uri : DocumentUri) (pos : Lsp.Position) (cPos : Nat)
    (ctx : Elab.ContextInfo) (lctx : LocalContext) (stx : Syntax)
    (id : Name) (hoverInfo : HoverInfo) (danglingDot : Bool) :
    IO (Array (Name × UInt8)) :=
  ctx.runMetaM lctx do
    let mut id := id
    if id.hasMacroScopes then
      if stx.getHeadInfo matches .original .. then
        id := id.eraseMacroScopes
      else
        return #[]
    let mut danglingDot := danglingDot
    if let .inside delta := hoverInfo then
      id := truncateId id delta
      danglingDot := false
    let env ← getEnv
    let mut preItems : Array ResolvableCompletionItem := #[]
    if id.isAtomic then
      for localDecl in ← getLCtx do
        if matchAtomicName id localDecl.userName danglingDot then
          preItems := preItems.push (mkResolvableItem uri pos cPos localDecl.userName.toString
            (id? := some (.fvar localDecl.fvarId)) (kind? := some .variable) (tags? := some #[]))
    let namespaces := collectSearchNamespaces ctx
    let addDeclItem (acc : Array ResolvableCompletionItem) (label declName : Name) (c : ConstantInfo) :
        MetaM (Array ResolvableCompletionItem) := do
      let (kind, tags) ← cachedDeclMeta declName c
      return acc.push (mkResolvableItem uri pos cPos label.toString
        (id? := some (.const declName)) (kind? := some kind) (tags? := some tags))
    phase "completion: local context"
    if !preItems.isEmpty then
      fastCompletionPushItems (encodeExtraItems preItems)
    -- 1. Imported declarations and namespaces via native Rust index (`map₁` before `map₂`,
    -- matching stock `forEligibleDeclsM` so label collisions keep the same item).
    let (unknownKinds, matchedNs) ← fastCompletionPushId env cPos namespaces id danglingDot
    let resolvedKinds ← resolveUnknownKinds env unknownKinds
    phase "completion: imported declarations"
    -- 2. Local declarations in the current file (`map₂`).
    let mut postItems : Array ResolvableCompletionItem := #[]
    let localDeclsRef ← IO.mkRef postItems
    env.constants.map₂.forM fun declName c => do
      if Lean.Meta.allowCompletion env declName then
        if let some label ← bestLabelLocal? namespaces declName id danglingDot then
          let cur ← localDeclsRef.get
          localDeclsRef.set (← addDeclItem cur label declName c)
    postItems ← localDeclsRef.get
    phase "completion: local declarations"
    -- 3. Explicitly opened declarations and aliases (single pass over `aliasState`, including root `.anonymous`).
    let matchAlias (ns alias : Name) : Bool :=
      if ns.isPrefixOf alias then
        matchAtomicName id (alias.replacePrefix ns .anonymous) danglingDot
      else
        false
    let mut simpleOpenNs : Array Name := #[]
    for openDecl in ctx.openDecls do
      match openDecl with
      | .explicit openedId resolvedId =>
        if let some c := env.find? resolvedId then
          if Lean.Meta.allowCompletion env resolvedId && matchAtomicName id openedId danglingDot then
            postItems ← addDeclItem postItems (.mkSimple openedId.getString!) resolvedId c
      | .simple ns _ =>
        simpleOpenNs := simpleOpenNs.push ns
    let mut currNsPrefixes : Array Name := #[]
    let mut cur := ctx.currNamespace
    while !cur.isAnonymous do
      currNsPrefixes := currNsPrefixes.push cur
      match cur with
      | .str p _ => cur := p
      | _ => break
    currNsPrefixes := currNsPrefixes.push .anonymous
    let postRef ← IO.mkRef postItems
    let aliasState := getAliasState env
    aliasState.forM fun alias declNames => do
      let matched :=
        simpleOpenNs.any (matchAlias · alias) || currNsPrefixes.any (matchAlias · alias)
      if matched then
        for declName in declNames do
          if let some c := env.find? declName then
            if Lean.Meta.allowCompletion env declName then
              let cur ← postRef.get
              postRef.set (← addDeclItem cur (.mkSimple alias.getString!) declName c)
    postItems ← postRef.get
    phase "completion: aliases"
    -- 4. Keywords.
    if !danglingDot then
      if let .str .anonymous s := id then
        let keywords := Parser.getTokenTable env
        for keyword in keywords.findPrefix s do
          postItems := postItems.push (mkResolvableItem uri pos cPos keyword
            (kind? := some .keyword) (detail? := some "keyword"))
    phase "completion: keywords"
    -- 5. Namespaces (snapshot-verified against `env.isNamespace` and `!env.contains`).
    for (ns, label) in matchedNs do
      if env.isNamespace ns && !env.contains ns then
        postItems := postItems.push (mkResolvableItem uri pos cPos label.toString
          (kind? := some .module) (detail? := some "namespace"))
    if !postItems.isEmpty then
      fastCompletionPushItems (encodeExtraItems postItems)
    phase "completion: namespaces"
    return resolvedKinds

private def fastDotCompletion
    (uri : DocumentUri) (pos : Lsp.Position) (cPos : Nat)
    (ctx : Elab.ContextInfo) (info : Elab.TermInfo) :
    IO (Array (Name × UInt8)) :=
  ctx.runMetaM info.lctx do
    let typeNames ← try
      getDotCompletionTypeNames (← instantiateMVars (← inferType info.expr))
    catch _ =>
      pure #[]
    if typeNames.isEmpty then return #[]
    let env ← getEnv
    let (unknownKinds, ambiguous) ← fastCompletionPushDot env cPos typeNames
    let resolvedKinds ← resolveUnknownKinds env unknownKinds
    let mut extra : Array ResolvableCompletionItem := #[]
    for declName in ambiguous do
      if let some c := env.find? declName then
        if ← isDotCompletionMethodFast declName.getPrefix c then
          let (kind, tags) ← cachedDeclMeta declName c
          extra := extra.push (mkResolvableItem uri pos cPos c.name.getString!
            (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags))
    let typeMatches (p : Name) : Bool :=
      let up := (privateToUserName? p).getD p
      typeNames.any fun t => (privateToUserName? t).getD t == up
    let extraRef ← IO.mkRef extra
    env.constants.map₂.forM fun declName c => do
      if typeMatches declName.getPrefix && Lean.Meta.allowCompletion env declName then
        if let some normName ← normPrivateName? declName then
          if ← isDotCompletionMethodFast normName.getPrefix c then
            let (kind, tags) ← cachedDeclMeta declName c
            extraRef.modify (·.push (mkResolvableItem uri pos cPos c.name.getString!
              (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags)))
    extra ← extraRef.get
    if !extra.isEmpty then
      fastCompletionPushItems (encodeExtraItems extra)
    return resolvedKinds

private def fastDotIdCompletion
    (uri : DocumentUri) (pos : Lsp.Position) (cPos : Nat)
    (ctx : Elab.ContextInfo) (lctx : LocalContext) (id : Name) (expectedType? : Option Expr) :
    IO (Array (Name × UInt8)) :=
  ctx.runMetaM lctx do
    let some expectedType := expectedType? | return #[]
    let typeNames ← getDotIdCompletionTypeNames expectedType
    if typeNames.isEmpty then return #[]
    if !id.isAnonymous && !id.isAtomic then return #[]
    let filterStr := match id with | .str .anonymous s => s | _ => ""
    let env ← getEnv
    let (unknownKinds, ambiguous) ← fastCompletionPushDotId env cPos typeNames filterStr
    let resolvedKinds ← resolveUnknownKinds env unknownKinds
    let mut extra : Array ResolvableCompletionItem := #[]
    for declName in ambiguous do
      if let some c := env.find? declName then
        if ← isDotIdCompletionMethodFast typeNames c then
          let (kind, tags) ← cachedDeclMeta declName c
          extra := extra.push (mkResolvableItem uri pos cPos c.name.getString!
            (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags))
    let typeMatches (p : Name) : Bool :=
      let up := (privateToUserName? p).getD p
      typeNames.any fun t => (privateToUserName? t).getD t == up
    let extraRef ← IO.mkRef extra
    env.constants.map₂.forM fun declName c => do
      if typeMatches declName.getPrefix && Lean.Meta.allowCompletion env declName then
        if let some normName ← normPrivateName? declName then
          if ← isDotIdCompletionMethodFast typeNames c then
            if id.isAnonymous then
              let (kind, tags) ← cachedDeclMeta declName c
              extraRef.modify (·.push (mkResolvableItem uri pos cPos c.name.getString!
                (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags)))
            else if let some label ← matchDeclName? normName.getPrefix id false normName then
              let (kind, tags) ← cachedDeclMeta declName c
              extraRef.modify (·.push (mkResolvableItem uri pos cPos label.toString
                (id? := some (.const c.name)) (kind? := some kind) (tags? := some tags)))
    extra ← extraRef.get
    if !extra.isEmpty then
      fastCompletionPushItems (encodeExtraItems extra)
    return resolvedKinds

private def findCompletionFastJson
    (uri : DocumentUri) (pos : Lsp.Position) (fileMap : FileMap)
    (hoverPos : String.Pos.Raw) (cmdStx : Syntax) (infoTree : Elab.InfoTree)
    (caps : ClientCapabilities) : IO String := do
  let (prioritizedPartitions, isComplete) :=
    findPrioritizedCompletionPartitionsAt fileMap hoverPos cmdStx infoTree
  let tk ← RequestCancellationToken.new
  let mut resolvedKinds : Array (Name × UInt8) := #[]
  fastCompletionBegin
  for partition in prioritizedPartitions do
    fastCompletionBegin
    resolvedKinds := #[]
    for (i, cPos) in partition do
      match i.info with
      | .id stx id danglingDot lctx .. =>
        let r ← fastIdCompletion uri pos cPos i.ctx lctx stx id i.hoverInfo danglingDot
        resolvedKinds := resolvedKinds ++ r
      | .dot info .. =>
        let r ← fastDotCompletion uri pos cPos i.ctx info
        resolvedKinds := resolvedKinds ++ r
      | .dotId _ id lctx expectedType? =>
        let r ← fastDotIdCompletion uri pos cPos i.ctx lctx id expectedType?
        resolvedKinds := resolvedKinds ++ r
      | .fieldId _ id lctx structName =>
        let cs ← match ← (fieldIdCompletion uri pos cPos i.ctx lctx id structName).run tk with
          | .ok cs => pure cs | .error _ => pure #[]
        if !cs.isEmpty then
          fastCompletionPushItems (encodeExtraItems cs)
      | .option stx =>
        let cs ← optionCompletion uri pos cPos i.ctx stx caps
        if !cs.isEmpty then
          fastCompletionPushItems (encodeExtraItems cs)
      | .errorName _ partialId =>
        let cs ← errorNameCompletion uri pos cPos i.ctx partialId caps
        if !cs.isEmpty then
          fastCompletionPushItems (encodeExtraItems cs)
      | .endSection _ id? danglingDot scopeNames =>
        let cs ← endSectionCompletion uri pos cPos id? danglingDot scopeNames
        if !cs.isEmpty then
          fastCompletionPushItems (encodeExtraItems cs)
      | .tactic .. =>
        let cs ← tacticCompletion uri pos cPos i.ctx
        if !cs.isEmpty then
          fastCompletionPushItems (encodeExtraItems cs)
      | _ => pure ()
    if ← fastCompletionHasItems then
      break
  phase "completion: collected"
  let out ← fastCompletionFinish uri pos.line pos.character (!isComplete) resolvedKinds
  phase "completion: compressed"
  return out

end FastCompletion

def handleCompletion (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CompletionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    let text := doc.meta.text
    let pos := text.lspPosToUtf8Pos p.position
    phase "completion: start"
    let cmdData? := (FileWorker.findCompletionCmdDataAtPos doc pos).get
    phase "completion: command data"
    match cmdData? with
    | none => return "{\"ok\":{\"isIncomplete\":true,\"items\":[]}}"
    | some (cmdStx, infoTree) =>
      findCompletionFastJson doc.meta.uri p.position text pos cmdStx infoTree initParams.capabilities

def handleCompletionItemResolve (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CompletionItem) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleCompletionItemResolve p)

def handleDocumentHighlight (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := DocumentHighlightParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleDocumentHighlight p)

def handleDocumentSymbol (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := DocumentSymbolParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleDocumentSymbol p)

def handleFoldingRange (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := FoldingRangeParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleFoldingRange p)

def handleSignatureHelp (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := SignatureHelpParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleSignatureHelp p)

def handleSemanticTokensFull (doc : EditableDocument) (initParams : InitializeParams)
    (paramsJson : String) (isComplete : Bool) : IO String := do
  match parseJsonParam (α := SemanticTokensParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok _ =>
    let rc ← mkRequestContext doc initParams
    let act : RequestM SemanticTokens := do
      let (snaps, _, _) ← doc.cmdSnaps.getFinishedPrefix
      FileWorker.computeSemanticTokens doc 0 none snaps
    match ← (act.run rc).toBaseIO with
    | .error e => return encodeErr e.code e.message
    | .ok val => return encodeOkPartial (toJson val) isComplete

def handleSemanticTokensRange (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := SemanticTokensRangeParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p => runRequestJson doc initParams (FileWorker.handleSemanticTokensRange p)

def initInlayHintState (firstAfterEdit : Bool) : IO FileWorker.InlayHintState :=
  pure { FileWorker.InlayHintState.init with isFirstRequestAfterEdit := firstAfterEdit }

def handleInlayHintsDidChange (uri : String) (mod : Name) (version : Nat)
    (text : FileMap) (initParams : InitializeParams)
    (state : FileWorker.InlayHintState) (paramsJson : String) :
    IO (FileWorker.InlayHintState × Bool) := do
  match parseJsonParam (α := DidChangeTextDocumentParams) paramsJson with
  | .error _ => return ({ FileWorker.InlayHintState.init with isFirstRequestAfterEdit := true }, false)
  | .ok p =>
    let doc ← buildMetaDocument uri mod version text
    let rc ← mkRequestContext doc initParams
    match ← ((FileWorker.handleInlayHintsDidChange p).run state |>.run rc).toBaseIO with
    | .error _ => return ({ FileWorker.InlayHintState.init with isFirstRequestAfterEdit := true }, false)
    | .ok ((), state') => return (state', state'.lastEditTimestamp?.isNone)

def handleInlayHintsCancelled (text : FileMap)
    (state : FileWorker.InlayHintState) : IO String := do
  let lspInlayHints ← state.oldInlayHints.mapM (·.toLspInlayHint text)
  return encodeOkPartial (toJson lspInlayHints) false

def handleInlayHints (doc : EditableDocument) (initParams : InitializeParams)
    (state : FileWorker.InlayHintState) (paramsJson : String) (isComplete : Bool) :
    IO (String × FileWorker.InlayHintState) := do
  match parseJsonParam (α := InlayHintParams) paramsJson with
  | .error e => return (encodeErr e.code e.message, state)
  | .ok p =>
    let rc ← mkRequestContext doc initParams
    let runState := { state with lastEditTimestamp? := none }
    match ← (FileWorker.handleInlayHints p runState |>.run rc).toBaseIO with
    | .error e => return (encodeErr e.code e.message, state)
    | .ok (resp, state') =>
      let state' := { state' with lastEditTimestamp? := state.lastEditTimestamp? }
      return (encodeOkPartial (toJson resp.response) (resp.isComplete && isComplete), state')

private def mkImportText (ctx : Elab.ContextInfo) (mod : Name) : String := Id.run do
  let mut text := s!"import {mod}\n"
  if let some parentDecl := ctx.parentDecl? then
    if isMarkedMeta ctx.env parentDecl then
      text := s!"meta {text}"
      if !isPrivateName parentDecl then
        text := s!"public {text}"
    else if ctx.env.isExporting then
      text := s!"public {text}"
  text

private def headerImportInsertionRange (doc : EditableDocument) : Lsp.Range :=
  let text := doc.meta.text
  let pos : Lsp.Position :=
    match doc.initSnap.stx.getTailPos? with
    | some headerTailPos => {
        line := (text.utf8PosToLspPos headerTailPos |>.line) + 1
        character := 0
      }
    | none => { line := 0, character := 0 }
  ⟨pos, pos⟩

private structure FinishCodeActionParams where
  params : CodeActionParams
  version : Nat
  kind : String
  base : Array CodeAction
  queryResults : Array LeanQueriedModule
  deriving FromJson

private structure FinishCodeActionResolveParams where
  action : CodeAction
  version : Nat
  queryResults : Array LeanQueriedModule
  deriving FromJson

def handleCodeAction (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CodeActionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    runDirectJson doc initParams do
      let baseTask ← Server.handleCodeAction p
      let base ← match baseTask.get with
        | .ok acts => pure acts
        | .error e => throw e
      let isSourceAction := p.context.only?.any fun only =>
        only.contains "source" || only.contains "source.organizeImports"
      if isSourceAction then
        let unknownIdentifierRanges ← FileWorker.waitAllUnknownIdentifierMessageRanges doc
        if unknownIdentifierRanges.isEmpty then
          return toJson base
        return toJson <| base.push <| FileWorker.importAllUnknownIdentifiersCodeAction p "source.organizeImports"
      let requestedRange := doc.meta.text.lspRangeToUtf8Range p.range
      let (unknownIdentifierRanges, isAnyUnknownIdentifierMessage) ←
        FileWorker.waitUnknownIdentifierRanges doc requestedRange
      if unknownIdentifierRanges.isEmpty then
        return toJson base
      let queries ← FileWorker.computeQueries doc requestedRange.stop
      if queries.isEmpty then
        return toJson base
      let kind := if isAnyUnknownIdentifierMessage then "quickfix" else "refactor"
      return Json.mkObj [
        ("__leapQueryModule", Json.mkObj [
          ("phase", toJson "codeAction"),
          ("version", toJson doc.meta.version),
          ("kind", toJson kind),
          ("base", toJson base),
          ("queries", toJson (queries.map (·.toLeanModuleQuery)))
        ])
      ]

def finishCodeAction (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := FinishCodeActionParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok fp =>
    runDirectJson doc initParams do
      if doc.meta.version != fp.version then
        throw (RequestError.mk .contentModified "Document changed while computing unknown identifier code actions")
      let requestedRange := doc.meta.text.lspRangeToUtf8Range fp.params.range
      let queries ← FileWorker.computeQueries doc requestedRange.stop
      if queries.isEmpty || fp.queryResults.isEmpty then
        return toJson fp.base
      let importInsertionRange := headerImportInsertionRange doc
      let mut unknownIdentifierCodeActions : Array CodeAction := #[]
      let mut hasUnambiguousImportCodeAction := false
      for query in queries, result in fp.queryResults do
        for ⟨mod, decl, isExactMatch⟩ in result do
          let isDeclInEnv := query.ctx.env.contains decl
          if !isDeclInEnv && mod == query.ctx.env.mainModule then
            continue
          let insertion := query.determineInsertion decl
          if !isDeclInEnv then
            unknownIdentifierCodeActions := unknownIdentifierCodeActions.push {
              title := s!"Import {insertion.fullName} from {mod}"
              kind? := fp.kind
              edit? := WorkspaceEdit.ofTextDocumentEdit {
                textDocument := doc.versionedIdentifier
                edits := #[
                  {
                    range := importInsertionRange
                    newText := mkImportText query.ctx mod
                  },
                  insertion.edit
                ]
              }
              data? := some <| toJson <| FileWorker.mkUnknownIdentifierCodeActionData fp.params
            }
            if isExactMatch then
              hasUnambiguousImportCodeAction := true
          else
            unknownIdentifierCodeActions := unknownIdentifierCodeActions.push {
              title := s!"Change to {insertion.fullName}"
              kind? := fp.kind
              edit? := WorkspaceEdit.ofTextDocumentEdit {
                textDocument := doc.versionedIdentifier
                edits := #[insertion.edit]
              }
              data? := some <| toJson <| FileWorker.mkUnknownIdentifierCodeActionData fp.params
            }
      if hasUnambiguousImportCodeAction then
        unknownIdentifierCodeActions := unknownIdentifierCodeActions.push <|
          FileWorker.importAllUnknownIdentifiersCodeAction fp.params "quickfix"
      return toJson (fp.base ++ unknownIdentifierCodeActions)

def handleCodeActionResolve (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := CodeAction) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok p =>
    runDirectJson doc initParams do
      let some dataJson := p.data?
        | throw (RequestError.invalidParams "Expected a data field on CodeAction.")
      let data ← match Server.parseRequestParams CodeActionResolveData dataJson with
        | .ok d => pure d
        | .error e => throw e
      if data.providerName == FileWorker.importUnknownIdentifiersProvider then
        return toJson p
      if data.providerName == FileWorker.importAllUnknownIdentifiersProvider then
        let unknownIdentifierRanges ← FileWorker.waitAllUnknownIdentifierMessageRanges doc
        if unknownIdentifierRanges.isEmpty then
          return toJson p
        let queries ← unknownIdentifierRanges.flatMapM fun r => FileWorker.computeQueries doc r.stop
        if queries.isEmpty then
          return toJson p
        return Json.mkObj [
          ("__leapQueryModule", Json.mkObj [
            ("phase", toJson "resolveImportAll"),
            ("version", toJson doc.meta.version),
            ("queries", toJson (queries.map (·.toLeanModuleQuery)))
          ])
        ]
      let task ← Server.handleCodeActionResolve p
      match task.get with
      | .ok resolved => return toJson resolved
      | .error e => throw e

def finishCodeActionResolve (doc : EditableDocument) (initParams : InitializeParams) (paramsJson : String) : IO String := do
  match parseJsonParam (α := FinishCodeActionResolveParams) paramsJson with
  | .error e => return encodeErr e.code e.message
  | .ok fp =>
    runDirectJson doc initParams do
      if doc.meta.version != fp.version then
        throw (RequestError.mk .contentModified "Document changed while resolving unknown identifier code actions")
      let unknownIdentifierRanges ← FileWorker.waitAllUnknownIdentifierMessageRanges doc
      if unknownIdentifierRanges.isEmpty then
        return toJson fp.action
      let queries ← unknownIdentifierRanges.flatMapM fun r => FileWorker.computeQueries doc r.stop
      if queries.isEmpty then
        return toJson fp.action
      let importInsertionRange := headerImportInsertionRange doc
      let mut edits : Array TextEdit := #[]
      let mut imports : Std.HashSet Name := ∅
      for q in queries, result in fp.queryResults do
        let some ⟨mod, decl, _⟩ := result.find? fun id =>
            id.isExactMatch && !q.ctx.env.contains id.decl
          | continue
        if mod == q.ctx.env.mainModule then
          continue
        let insertion := q.determineInsertion decl
        if !imports.contains mod then
          edits := edits.push {
            range := importInsertionRange
            newText := mkImportText q.ctx mod
          }
        edits := edits.push insertion.edit
        imports := imports.insert mod
      return toJson { fp.action with
        edit? := WorkspaceEdit.ofTextDocumentEdit {
          textDocument := doc.versionedIdentifier
          edits
        }
      }

private def serializeRefLoc (loc : Lsp.RefInfo.Location) : Json :=
  Json.mkObj [
    ("startLine", toJson loc.startPosLine),
    ("startChar", toJson loc.startPosCharacter),
    ("endLine", toJson loc.endPosLine),
    ("endChar", toJson loc.endPosCharacter),
    ("parentDecl", match loc.parentDecl? with | some s => toJson s | none => Json.null)
  ]

private def serializeRefEntry (ident : Lsp.RefIdent) (info : Lsp.RefInfo) : Json :=
  let identJson := match ident with
    | .const m n => Json.mkObj [("kind", "c"), ("m", toJson m), ("n", toJson n)]
    | .fvar m i  => Json.mkObj [("kind", "f"), ("m", toJson m), ("i", toJson i)]
  Json.mkObj [
    ("ident", identJson),
    ("definition", match info.definition? with | some l => serializeRefLoc l | none => Json.null),
    ("usages", Json.arr (info.usages.map serializeRefLoc))
  ]

def collectSnapRefs (text : FileMap) (snap : SnapInput) : IO (Lsp.ModuleRefs × Lsp.Decls) := do
  let tree := combineInfoTrees text snap.env snap.stx snap.infoTrees
  findModuleRefs text #[tree] (localVars := true) |>.toLspModuleRefs

def encodeModuleRefs (version : Nat) (modName : String) (header : SnapInput)
    (parts : Array (Lsp.ModuleRefs × Lsp.Decls)) : IO String := do
  let mut mergedRefs : Lsp.ModuleRefs := ∅
  let mut mergedDecls : Lsp.Decls := ∅
  for (refs, decls) in parts do
    for (ident, info) in refs do
      mergedRefs := mergedRefs.alter ident fun
        | some existing => some {
            definition? := existing.definition?.orElse fun _ => info.definition?
            usages := existing.usages ++ info.usages
          }
        | none => some info
    mergedDecls := mergedDecls.insertMany decls
  let directImports := collectImports ⟨header.stx⟩
  let importsJson := directImports.map fun i =>
    Json.mkObj [
      ("module", toJson i.module),
      ("isPrivate", toJson i.isPrivate),
      ("isAll", toJson i.isAll),
      ("isMeta", toJson i.isMeta)
    ]
  let mut refEntries : Array Json := #[]
  for (ident, info) in mergedRefs do
    refEntries := refEntries.push (serializeRefEntry ident info)
  let payload := Json.mkObj [
    ("version", toJson version),
    ("module", toJson modName),
    ("isSetupFailure", toJson false),
    ("directImports", Json.arr importsJson),
    ("references", Json.arr refEntries),
    ("decls", toJson mergedDecls)
  ]
  return payload.compress

end LeapServer
