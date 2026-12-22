module

public import LeapRefinement.Transfer.Twin.StringSchemaM4
meta import Layered.Check.Unwind

/-! Source replay for the dependency walks used in declaration validation. -/

open Lean Elab Tactic Meta Leap.Refinement.Fixpoint in
/-- Bind memo and worklist operations without splitting their internal branches. -/
local elab "deps_read_step " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let type ← instantiateMVars decl.type
  let some (_, lhs, _) := type.eq? | throwError "expected a dependency step equation"
  if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
    let value := mkIdent (← mkFreshUserName `value)
    evalTactic (← `(tactic| obtain ⟨$value, -, $h:ident⟩ := bind_eq_ok $h:ident))
  else
    evalTactic (← `(tactic| unwind_step $h:ident))

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev DepsResult := core.result.Result Unit (error_ast.Error error.Diagnostic)
private abbrev DepsTodo := alloc.vec.Vec U32

private structure DepsReads (s : parse.Input) : Prop where
  packed : ArenaWF s.t.scope.packed
  extra : ArenaWF s.t.scope.extra
  levelArgs : ArenaWF s.t.scope.level_args
  levels : ArenaWF s.t.u.levels
  names : ArenaWF s.env.names
  nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  closures : ∀ current, s.views.current = some current →
    FlatBaseOK GetKind.VecU64.kind.record s.views.closures

private theorem DepsReads.congr {s t : parse.Input} (wf : DepsReads s)
    (terms : t.t = s.t) (env : t.env = s.env) (views : t.views = s.views) :
    DepsReads t :=
  ⟨terms.symm ▸ wf.packed, terms.symm ▸ wf.extra, terms.symm ▸ wf.levelArgs, terms.symm ▸ wf.levels,
    env.symm ▸ wf.names, env.symm ▸ wf.nameMap, env.symm ▸ wf.declMap,
    views.symm ▸ wf.closures⟩

private theorem string_support_reads {s t : parse.Input} {r : DepsResult}
    (wf : DepsReads s) (run : parse.Input.string_literal_support s = .ok (r, t)) :
    DepsReads t := by
  unfold parse.Input.string_literal_support at run
  unwind run
  all_goals
    cases Result.ok_injective run
    exact wf.congr rfl rfl rfl

private theorem byte_array_support_reads {s t : parse.Input} {r : DepsResult}
    (wf : DepsReads s) (run : parse.Input.byte_array_literal_support s = .ok (r, t)) :
    DepsReads t := by
  unfold parse.Input.byte_array_literal_support at run
  unwind run
  all_goals
    cases Result.ok_injective run
    exact wf.congr rfl rfl rfl

private theorem deps_body_suffix {α : Type} {body : Body pureSignature α}
    {own : Option InputId} {cursor tail : Cursor pureSignature} {out : α}
    (legal : AllReplies (LegalReply pureSessionProgram.closures own) cursor)
    (run : body.eval body.entry cursor = .ok (out, tail)) :
    AllReplies (LegalReply pureSessionProgram.closures own) tail := by
  obtain ⟨consumed, eq⟩ := body_prefix _ _ run
  exact allReplies_suffix (eq ▸ legal)

private theorem string_support_replay {s next : parse.Input} {out : DepsResult}
    {own : Option InputId} {cursor tail : Cursor pureSignature}
    (wf : DepsReads s) (legal : AllReplies (LegalReply pureSessionProgram.closures own) cursor)
    (run : (Twin.Body.Kernel.parse.Input.string_literal_support s).eval
      (Twin.Body.Kernel.parse.Input.string_literal_support s).entry cursor = .ok ((out, next), tail)) :
    s.string_literal_support = .ok (out, next) ∧ DepsReads next := by
  have source := parse.Input.string_literal_support_src wf.packed wf.extra wf.levelArgs wf.levels
    wf.names wf.nameMap wf.declMap wf.closures legal run
  exact ⟨source, string_support_reads wf source⟩

private theorem byte_array_support_replay {s next : parse.Input} {out : DepsResult}
    {own : Option InputId} {cursor tail : Cursor pureSignature}
    (wf : DepsReads s) (legal : AllReplies (LegalReply pureSessionProgram.closures own) cursor)
    (run : (Twin.Body.Kernel.parse.Input.byte_array_literal_support s).eval
      (Twin.Body.Kernel.parse.Input.byte_array_literal_support s).entry cursor = .ok ((out, next), tail)) :
    s.byte_array_literal_support = .ok (out, next) ∧ DepsReads next := by
  have source := parse.Input.byte_array_literal_support_src wf.packed wf.extra wf.levelArgs wf.levels
    wf.names wf.nameMap wf.declMap wf.closures legal run
  exact ⟨source, byte_array_support_reads wf source⟩

private abbrev DepsOut := DepsResult × parse.Input × DepsTodo
private abbrev DepsJump := (parse.Input × DepsTodo) ⊕ DepsOut
private abbrev DepsPhase := (DepsTodo × U32 × U32) ⊕ DepsJump
private abbrev DepsBody (α : Type) :=
  MBody pureSignature Unit (fun _ => DepsTodo × parse.Input) (fun _ => DepsOut) α

open Lean Meta in
private meta partial def depsSourceHead (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if e.isLet then
    return ← depsSourceHead (e.letBody!.instantiate1 e.letValue!)
  if e.isAppOfArity ``Aeneas.Std.uncurry 5 then
    let pair := e.appArg!
    return ← depsSourceHead (mkApp2 (e.getArg! 3) (.proj ``Prod 0 pair) (.proj ``Prod 1 pair))
  if let .reduced next ← reduceMatcher? e then
    return ← depsSourceHead next
  if e.isAppOf ``Option.casesOn || e.isAppOf ``Option.rec ||
      e.isAppOf ``Prod.casesOn || e.isAppOf ``Prod.rec || e.isProj then
    let value ← whnfR e
    if value != e then return ← depsSourceHead value
  return e

open Lean Elab Term Meta in
/-- Extract the continuation after popping the worklist and reading a node. -/
local elab "deps_node_step% " loop:ident input:ident todo:ident node:ident kind:ident : term => do
  let sourceFn ← realizeGlobalConstNoOverloadWithInfo loop
  let s ← elabTerm input none
  let stack ← elabTerm todo none
  let node ← elabTerm node none
  let eqSuffix := if kind.getId == `twin then `eq_body else `eq_def
  let equation ← mkAppM (sourceFn ++ eqSuffix) #[stack, s]
  let some (_, _, rhs) := (← inferType equation).eq? | throwError "expected the loop equation"
  let body ← if kind.getId == `twin then
      depsSourceHead (mkApp2 (rhs.getArg! 4) (mkConst ``Unit.unit) (← mkAppM ``Prod.mk #[stack, s]))
    else pure rhs
  let e ← elabTerm (← `(0#u32)) none
  let pair ← mkAppM ``Prod.mk #[← mkAppM ``Option.some #[e], stack]
  let afterPop ← depsSourceHead (mkApp body.appArg! pair)
  let store := mkProj ``term.Terms 0 (mkProj ``parse.Input 0 s)
  let afterDeref ← depsSourceHead (mkApp afterPop.appArg! store)
  depsSourceHead (mkApp afterDeref.appArg! node)

private noncomputable def ordinaryDepsSource (s : parse.Input) (todo : DepsTodo) (node : scope_backend.NodeView) :
    Result DepsOut :=
  deps_node_step% parse.Input.check_dependencies_loop_loop s todo node source

private noncomputable def ordinaryDepsTwin (s : parse.Input) (todo : DepsTodo) (node : scope_backend.NodeView) :
    DepsBody DepsOut :=
  deps_node_step% Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop s todo node twin

private noncomputable def monotonicDepsSource (s : parse.Input) (todo : DepsTodo) (node : scope_backend.NodeView) :
    Result DepsOut :=
  deps_node_step% parse.Input.check_dependencies_monotonic_loop_loop s todo node source

private noncomputable def monotonicDepsTwin (s : parse.Input) (todo : DepsTodo) (node : scope_backend.NodeView) :
    DepsBody DepsOut :=
  deps_node_step% Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop_loop s todo node twin

set_option hygiene false in
local macro "deps_continue " reads:term : tactic => `(tactic| (
  obtain ⟨stepEq, rfl⟩ := MBody.evalWith_lift_ok actionRun
  have firstValue : Result.ok _ = Result.ok first := stepEq
  have firstEq := Result.ok_injective firstValue
  subst first
  obtain ⟨action, finish, run⟩ := bind_lift_ok run
  have actionValue : Result.ok _ = Result.ok action := finish
  have actionEq := Result.ok_injective actionValue
  subst action
  change (Aeneas.Std.bind (.ok _) _) = .ok out
  rw [bind_ok]
  change (Aeneas.Std.bind (.ok _) _) = .ok out
  rw [bind_ok]
  first
  | exact (MBody.evalWith_lift_ok run).1
  | exact (ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 $reads legal
))

private abbrev DepsNodeSpec
    (loop : DepsTodo → parse.Input → Result DepsOut)
    (source : parse.Input → DepsTodo → scope_backend.NodeView → Result DepsOut)
    (twin : parse.Input → DepsTodo → scope_backend.NodeView → DepsBody DepsOut)
    (node : scope_backend.NodeView) : Prop :=
  ∀ {s todo own call mid out tail},
    DepsReads s → AllReplies (LegalReply pureSessionProgram.closures own) mid →
    (∀ i (p : DepsTodo × parse.Input) cursor value rest, call i p cursor = .ok (value, rest) →
      (∃ pre, cursor = pre ++ rest) ∧ (DepsReads p.2 →
        AllReplies (LegalReply pureSessionProgram.closures own) cursor → loop p.1 p.2 = .ok value)) →
    (twin s todo node).evalWith call (twin s todo node).entry mid = .ok (out, tail) →
    source s todo node = .ok out

set_option hygiene false in
local macro "open_deps_node " source:ident twin:ident : tactic => `(tactic| (
  intro s todo own cc mid out tail wf legal ih run
  unfold $twin at run
  unfold $source
  dsimp only at run ⊢
))

private theorem ordinaryDepsConst (n : U32) (empty : Bool) :
    DepsNodeSpec parse.Input.check_dependencies_loop_loop ordinaryDepsSource ordinaryDepsTwin (.Const n empty) := by
  open_deps_node ordinaryDepsSource ordinaryDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨res, mid, inspect, actionRun⟩ := peeledRun
  have source := parse.views.Input.get_dependency_src wf.declMap wf.closures wf.names legal inspect
  rw [source, bind_ok]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue wf

private theorem ordinaryDepsNat :
    DepsNodeSpec parse.Input.check_dependencies_loop_loop ordinaryDepsSource ordinaryDepsTwin .Nat := by
  open_deps_node ordinaryDepsSource ordinaryDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_lift_ok actionRun
  clear actionRun
  obtain ⟨names, spellings, actionRun⟩ := peeledRun
  rw [spellings, bind_ok]
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨res, mid, inspect, actionRun⟩ := peeledRun
  have source := parse.Input.literal_dependencies_src wf.nameMap wf.declMap wf.closures wf.names legal inspect
  rw [source, bind_ok]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue wf

private theorem ordinaryDepsStr :
    DepsNodeSpec parse.Input.check_dependencies_loop_loop ordinaryDepsSource ordinaryDepsTwin .Str := by
  open_deps_node ordinaryDepsSource ordinaryDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨⟨res, next⟩, readTail, inspect, actionRun⟩ := peeledRun
  obtain ⟨source, after⟩ := @string_support_replay s next res own mid readTail wf legal inspect
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue after

private theorem ordinaryDepsByteArray :
    DepsNodeSpec parse.Input.check_dependencies_loop_loop ordinaryDepsSource ordinaryDepsTwin .ByteArray := by
  open_deps_node ordinaryDepsSource ordinaryDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨⟨res, next⟩, readTail, inspect, actionRun⟩ := peeledRun
  obtain ⟨source, after⟩ := @byte_array_support_replay s next res own mid readTail wf legal inspect
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue after

private theorem ordinaryDepsProj (n i a : U32) :
    DepsNodeSpec parse.Input.check_dependencies_loop_loop ordinaryDepsSource ordinaryDepsTwin (.Proj n i a) := by
  open_deps_node ordinaryDepsSource ordinaryDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_lift_ok actionRun
  clear actionRun
  obtain ⟨idx, cast, actionRun⟩ := peeledRun
  rw [cast, bind_ok]
  have peeledRun := bind_lift_ok actionRun
  clear actionRun
  obtain ⟨⟨seen, updatedMemo⟩, replaceRun, actionRun⟩ := peeledRun
  rw [replaceRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have peeledRun := bind_lift_ok actionRun
  clear actionRun
  obtain ⟨⟨deps, undo, nextTodo⟩, update, actionRun⟩ := peeledRun
  dsimp only at update
  rw [cast] at update
  erw [update, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨res, mid, inspect, actionRun⟩ := peeledRun
  have source := parse.views.Input.get_dependency_src
    (s := { s with dependencies := deps, dependency_undo := undo })
    wf.declMap wf.closures wf.names legal inspect
  rw [source, bind_ok]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue (wf.congr rfl rfl rfl)

private theorem ordinaryDepsNode (node : scope_backend.NodeView) :
    DepsNodeSpec parse.Input.check_dependencies_loop_loop ordinaryDepsSource ordinaryDepsTwin node := by
  cases node
  case Const n empty => exact ordinaryDepsConst n empty
  case Nat => exact ordinaryDepsNat
  case Str => exact ordinaryDepsStr
  case ByteArray => exact ordinaryDepsByteArray
  case Proj n i a => exact ordinaryDepsProj n i a
  all_goals open_deps_node ordinaryDepsSource ordinaryDepsTwin
  case Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ =>
    obtain ⟨first, liftRun, run⟩ := bind_lift_ok run
    rw [liftRun, bind_ok]
    obtain ⟨action, finish, run⟩ := bind_lift_ok run
    change (Aeneas.Std.bind _ _) = .ok out
    erw [finish, bind_ok]
    cases action with
    | inr out => exact (MBody.evalWith_lift_ok run).1
    | inl pair =>
      obtain ⟨next, todo⟩ := pair
      change parse.Input.check_dependencies_loop_loop todo next = .ok out
      apply (ih () (todo, next) _ _ _ (MBody.evalWith_call_ok run)).2 _ legal
      clear run
      cases first with
      | inl three =>
        obtain ⟨todo, a, b⟩ := three
        repeat' deps_read_step finish
        all_goals
          cases Result.ok_injective finish
          exact wf.congr rfl rfl rfl
      | inr step =>
        have eq := Result.ok_injective finish
        subst step
        -- A local memo edit keeps all three read stores.
        repeat' deps_read_step liftRun
        all_goals first
          | cases Result.ok_injective liftRun
            exact wf.congr rfl rfl rfl
          | cases Result.ok_injective liftRun

private theorem monotonicDepsConst (n : U32) (empty : Bool) :
    DepsNodeSpec parse.Input.check_dependencies_monotonic_loop_loop monotonicDepsSource monotonicDepsTwin (.Const n empty) := by
  open_deps_node monotonicDepsSource monotonicDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨res, mid, inspect, actionRun⟩ := peeledRun
  have source := parse.views.Input.get_dependency_src wf.declMap wf.closures wf.names legal inspect
  rw [source, bind_ok]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue wf

private theorem monotonicDepsNat :
    DepsNodeSpec parse.Input.check_dependencies_monotonic_loop_loop monotonicDepsSource monotonicDepsTwin .Nat := by
  open_deps_node monotonicDepsSource monotonicDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_lift_ok actionRun
  clear actionRun
  obtain ⟨names, spellings, actionRun⟩ := peeledRun
  rw [spellings, bind_ok]
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨res, mid, inspect, actionRun⟩ := peeledRun
  have source := parse.Input.literal_dependencies_src wf.nameMap wf.declMap wf.closures wf.names legal inspect
  rw [source, bind_ok]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue wf

private theorem monotonicDepsStr :
    DepsNodeSpec parse.Input.check_dependencies_monotonic_loop_loop monotonicDepsSource monotonicDepsTwin .Str := by
  open_deps_node monotonicDepsSource monotonicDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨⟨res, next⟩, readTail, inspect, actionRun⟩ := peeledRun
  obtain ⟨source, after⟩ := @string_support_replay s next res own mid readTail wf legal inspect
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue after

private theorem monotonicDepsByteArray :
    DepsNodeSpec parse.Input.check_dependencies_monotonic_loop_loop monotonicDepsSource monotonicDepsTwin .ByteArray := by
  open_deps_node monotonicDepsSource monotonicDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨⟨res, next⟩, readTail, inspect, actionRun⟩ := peeledRun
  obtain ⟨source, after⟩ := @byte_array_support_replay s next res own mid readTail wf legal inspect
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue after

private theorem monotonicDepsProj (n i a : U32) :
    DepsNodeSpec parse.Input.check_dependencies_monotonic_loop_loop monotonicDepsSource monotonicDepsTwin (.Proj n i a) := by
  open_deps_node monotonicDepsSource monotonicDepsTwin
  have splitRun := MBody.evalWith_bind_ok run
  clear run
  obtain ⟨first, afterAction, actionRun, run⟩ := splitRun
  have peeledRun := bind_lift_ok actionRun
  clear actionRun
  obtain ⟨⟨seen, memo⟩, memoRun, actionRun⟩ := peeledRun
  rw [memoRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have peeledRun := bind_lift_ok actionRun
  clear actionRun
  obtain ⟨nextTodo, todoRun, actionRun⟩ := peeledRun
  rw [todoRun, bind_ok]
  have peeledRun := bind_body_ok actionRun
  clear actionRun
  obtain ⟨res, mid, inspect, actionRun⟩ := peeledRun
  have source := parse.views.Input.get_dependency_src (s := { s with stream_memo := memo })
    wf.declMap wf.closures wf.names legal inspect
  rw [source, bind_ok]
  replace legal := deps_body_suffix legal inspect
  cases res <;> deps_continue (wf.congr rfl rfl rfl)

private theorem monotonicDepsNode (node : scope_backend.NodeView) :
    DepsNodeSpec parse.Input.check_dependencies_monotonic_loop_loop monotonicDepsSource monotonicDepsTwin node := by
  cases node
  case Const n empty => exact monotonicDepsConst n empty
  case Nat => exact monotonicDepsNat
  case Str => exact monotonicDepsStr
  case ByteArray => exact monotonicDepsByteArray
  case Proj n i a => exact monotonicDepsProj n i a
  all_goals open_deps_node monotonicDepsSource monotonicDepsTwin
  case Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ =>
    obtain ⟨first, liftRun, run⟩ := bind_lift_ok run
    rw [liftRun, bind_ok]
    obtain ⟨action, finish, run⟩ := bind_lift_ok run
    change (Aeneas.Std.bind _ _) = .ok out
    erw [finish, bind_ok]
    cases action with
    | inr out => exact (MBody.evalWith_lift_ok run).1
    | inl pair =>
      obtain ⟨next, todo⟩ := pair
      change parse.Input.check_dependencies_monotonic_loop_loop todo next = .ok out
      apply (ih () (todo, next) _ _ _ (MBody.evalWith_call_ok run)).2 _ legal
      clear run
      cases first with
      | inl three =>
        obtain ⟨todo, a, b⟩ := three
        repeat' deps_read_step finish
        all_goals
          cases Result.ok_injective finish
          exact wf.congr rfl rfl rfl
      | inr step =>
        have eq := Result.ok_injective finish
        subst step
        -- A local memo edit keeps all three read stores.
        repeat' deps_read_step liftRun
        all_goals first
          | cases Result.ok_injective liftRun
            exact wf.congr rfl rfl rfl
          | cases Result.ok_injective liftRun

open Lean Elab Tactic Meta in
/-- Apply the node replay after fixing its local arguments. -/
local elab "close_deps_node " proofName:ident " with " "[" args:ident,* "]" : tactic => withMainContext do
  let lemmaName ← realizeGlobalConstNoOverloadWithInfo proofName
  let arguments ← args.getElems.mapM fun arg => return (← getLocalDeclFromUserName arg.getId).toExpr
  (← getMainGoal).assign (mkAppN (mkConst lemmaName) arguments)
  replaceMainGoal []

-- The emitted dependency round contains nested branches for memo and journal updates.
theorem parse.Input.check_dependencies_loop_loop_src {s : parse.Input} {todo : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop todo s).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop todo s).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_loop_loop todo s = .ok out := by
  have wf : DepsReads s := ⟨packed, extra, levelArgs, levels, names, nameMap, declMap, closures⟩
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_loop_loop.eq_body] at run
  let spec (_ : Unit) (p : DepsTodo × parse.Input)
      (q : Cursor pureSignature) (out : DepsResult × parse.Input × DepsTodo)
      (rest : Cursor pureSignature) :=
    (∃ pre, q = pre ++ rest) ∧
      (DepsReads p.2 → AllReplies (LegalReply pureSessionProgram.closures o) q →
        parse.Input.check_dependencies_loop_loop p.1 p.2 = .ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (todo, s) q out rest run).2 wf legal
  clear run
  intro _ ⟨todo, s⟩ cc ih cursor out tail bodyRun
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ bodyRun, ?_⟩
  intro wf legal
  rw [parse.Input.check_dependencies_loop_loop.eq_def]
  have peeledRun := bind_lift_ok bodyRun
  clear bodyRun
  obtain ⟨⟨next, todo⟩, pop, popRun⟩ := peeledRun
  rw [pop, bind_ok]
  clear pop
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok popRun).1
  | some e =>
    obtain ⟨store, derefRun, viewRun⟩ := bind_lift_ok popRun
    clear popRun
    have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
    subst store
    obtain ⟨node, mid, inspect, run⟩ := bind_body_ok viewRun
    clear viewRun
    dsimp only
    rw [derefRun, bind_ok, scope_backend.Storage.view_node_src wf.packed wf.extra legal inspect, bind_ok]
    replace legal := deps_body_suffix legal inspect
    clear derefRun inspect
    close_deps_node ordinaryDepsNode with [node, s, todo, o, cc, mid, out, tail, wf, legal, ih, run]

/-- The wrapper returns the same dependency memo, traversal stack and verdict as the source. -/
theorem parse.Input.check_dependencies_loop_src {s : parse.Input} {todo : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_loop s todo).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_loop s todo).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_loop s todo = .ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_loop.eq_body] at run
  rw [parse.Input.check_dependencies_loop.eq_def]
  exact parse.Input.check_dependencies_loop_loop_src packed extra levelArgs levels names
    nameMap declMap closures legal run

private theorem dependency_mark_reads {s t : parse.Input} {e : U32} {old : Bool}
    (wf : DepsReads s) (run : parse.Input.mark_dependency s e = .ok (old, t)) :
    DepsReads t := by
  unfold parse.Input.mark_dependency at run
  unwind run
  all_goals
    cases Result.ok_injective run
    exact wf.congr rfl rfl rfl

-- The recording round updates the stream memo and preserves the term and declaration reads.
theorem parse.Input.check_dependencies_monotonic_loop_loop_src {s : parse.Input} {todo : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop_loop todo s).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop_loop todo s).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_monotonic_loop_loop todo s = .ok out := by
  have wf : DepsReads s := ⟨packed, extra, levelArgs, levels, names, nameMap, declMap, closures⟩
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop_loop.eq_body] at run
  let spec (_ : Unit) (p : DepsTodo × parse.Input)
      (q : Cursor pureSignature) (out : DepsResult × parse.Input × DepsTodo)
      (rest : Cursor pureSignature) :=
    (∃ pre, q = pre ++ rest) ∧
      (DepsReads p.2 → AllReplies (LegalReply pureSessionProgram.closures o) q →
        parse.Input.check_dependencies_monotonic_loop_loop p.1 p.2 = .ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (todo, s) q out rest run).2 wf legal
  clear run
  intro _ ⟨todo, s⟩ cc ih cursor out tail bodyRun
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ bodyRun, ?_⟩
  intro wf legal
  rw [parse.Input.check_dependencies_monotonic_loop_loop.eq_def]
  have peeledRun := bind_lift_ok bodyRun
  clear bodyRun
  obtain ⟨⟨next, todo⟩, pop, popRun⟩ := peeledRun
  rw [pop, bind_ok]
  clear pop
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none => exact (MBody.evalWith_lift_ok popRun).1
  | some e =>
    obtain ⟨store, derefRun, viewRun⟩ := bind_lift_ok popRun
    clear popRun
    have storeEq : store = s.t.scope := (Result.ok_injective derefRun).symm
    subst store
    obtain ⟨node, mid, inspect, run⟩ := bind_body_ok viewRun
    clear viewRun
    dsimp only
    rw [derefRun, bind_ok, scope_backend.Storage.view_node_src wf.packed wf.extra legal inspect, bind_ok]
    replace legal := deps_body_suffix legal inspect
    clear derefRun inspect
    close_deps_node monotonicDepsNode with [node, s, todo, o, cc, mid, out, tail, wf, legal, ih, run]

/-- The wrapper returns the same dependency memo, traversal stack and verdict as the source. -/
theorem parse.Input.check_dependencies_monotonic_loop_src {s : parse.Input} {todo : alloc.vec.Vec U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop s todo).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop s todo).entry q = .ok (out, rest)) :
    parse.Input.check_dependencies_monotonic_loop s todo = .ok out := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_monotonic_loop.eq_body] at run
  rw [parse.Input.check_dependencies_monotonic_loop.eq_def]
  exact parse.Input.check_dependencies_monotonic_loop_loop_src packed extra levelArgs levels names
    nameMap declMap closures legal run

theorem parse.Input.check_dependencies_monotonic_src {s out : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic s root).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies_monotonic s root).entry q = .ok ((r, out), rest)) :
    s.check_dependencies_monotonic root = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies_monotonic.eq_body] at run
  rw [parse.Input.check_dependencies_monotonic.eq_def]
  obtain ⟨⟨todo, emptyTodo⟩, take, run⟩ := body_bind_lift_ok run
  rw [take, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, clearTodo, run⟩ := body_bind_lift_ok run
  rw [clearTodo, bind_ok]
  obtain ⟨memo, mark, run⟩ := body_bind_lift_ok run
  rw [mark, bind_ok]
  obtain ⟨_, push, run⟩ := body_bind_lift_ok run
  rw [push, bind_ok]
  obtain ⟨⟨_, _, _⟩, _, loop, run⟩ := body_bind_ok run
  have sourceLoop := parse.Input.check_dependencies_monotonic_loop_src
    (s := { s with stream_memo := memo, dep_todo := emptyTodo })
    packed extra levelArgs levels names nameMap declMap closures legal loop
  rw [sourceLoop, bind_ok]
  exact (body_lift_ok run).1

/-- Replay both dependency walks with the same verdict, memo and returned input as the source. -/
theorem parse.Input.check_dependencies_src {s out : parse.Input} {e : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (packed : ArenaWF s.t.scope.packed) (extra : ArenaWF s.t.scope.extra)
    (levelArgs : ArenaWF s.t.scope.level_args) (levels : ArenaWF s.t.u.levels)
    (names : ArenaWF s.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies s e).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies s e).entry q = .ok ((r, out), rest)) :
    s.check_dependencies e = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.check_dependencies.eq_body] at run
  rw [parse.Input.check_dependencies.eq_def]
  have wf : DepsReads s := ⟨packed, extra, levelArgs, levels, names, nameMap, declMap, closures⟩
  by_cases recording : s.recording_deps = true
  · rw [ite_eq_left recording]
    replace run := (body_dite_pos recording).symm.trans run
    obtain ⟨hit, memo, run⟩ := body_bind_lift_ok run
    rw [memo, bind_ok]
    by_cases cached : hit = true
    · rw [ite_eq_left cached]
      exact (body_lift_ok ((body_dite_pos cached).symm.trans run)).1
    · rw [ite_eq_right cached]
      exact parse.Input.check_dependencies_monotonic_src packed extra levelArgs levels names
        nameMap declMap closures legal ((body_dite_neg cached).symm.trans run)
  rw [ite_eq_right recording]
  replace run := (body_dite_neg recording).symm.trans run
  iterate 2
    obtain ⟨_, liftRun, run⟩ := body_bind_lift_ok run
    rw [liftRun, bind_ok]
  obtain ⟨deps, cover, run⟩ := body_bind_lift_ok run
  rw [cover, bind_ok]
  obtain ⟨⟨old, next⟩, mark, run⟩ := body_bind_lift_ok run
  rw [mark, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  by_cases hit : old = true
  · rw [ite_eq_left hit]
    exact (body_lift_ok ((body_dite_pos hit).symm.trans run)).1
  rw [ite_eq_right hit]
  replace run := (body_dite_neg hit).symm.trans run
  have after := dependency_mark_reads (wf.congr (t := { s with dependencies := deps }) rfl rfl rfl) mark
  obtain ⟨⟨todo, emptyTodo⟩, take, run⟩ := body_bind_lift_ok run
  rw [take, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  iterate 2
    obtain ⟨_, liftRun, run⟩ := body_bind_lift_ok run
    rw [liftRun, bind_ok]
  obtain ⟨⟨r, afterLoop, todo⟩, mid, loop, run⟩ := body_bind_ok run
  let reads : DepsReads { next with dep_todo := emptyTodo } := after.congr rfl rfl rfl
  rw [parse.Input.check_dependencies_loop_src reads.packed reads.extra reads.levelArgs reads.levels reads.names
    reads.nameMap reads.declMap reads.closures legal loop, bind_ok]
  exact (body_lift_ok run).1

end Leap.Host.Transfer
