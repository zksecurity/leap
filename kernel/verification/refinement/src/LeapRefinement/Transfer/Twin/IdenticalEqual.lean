module

public import LeapRefinement.Terms.Store
public import LeapRefinement.Transfer.Twin.ScopeBackendM4
public import LeapRefinement.Transfer.ReplyAgreement
import LeapRefinement.Transfer.Twin.ProjectionReplay
public meta import Lean
meta import LeapRefinement.Transfer.Derive

/-! Source transfers for the structural equality used by the identical-declaration check. -/

public section

-- The loop proof follows the returned state through both universe reads and their nested dispatch.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.level_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.level_loop
  with "2.1.0.0"

-- The wrapper checks agreement on the initialized comparison worklist.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.level_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.level
  with "1.1.0.0"

-- Each pooled argument may dispatch into a universe comparison.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.expr_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr_loop0_loop0
  with "1.1.0.0"

derive_transfer_source Leap.Host.Transfer.IdenticalEqual.const_args_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args
  with "0.0.0" "0.1.0" "0.2.0"

derive_transfer_source Leap.Host.Transfer.IdenticalEqual.nat_literal_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.nat_literal
  with "0.0.0" "0.4.0"

derive_transfer_source Leap.Host.Transfer.IdenticalEqual.str_literal_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_literal
  with "0.0.0" "0.5.0"

derive_transfer_source Leap.Host.Transfer.IdenticalEqual.byte_array_literal_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.byte_array_literal
  with "0.0.0" "0.6.0"

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Host.Accessors Leap.Refinement.Terms
open Leap.Host.Generated (PageRecordKind)

private abbrev EqualTodo := alloc.vec.Vec (U32 × U32)

-- Read the generated continuation after both packed-node views have returned.
open Lean Elab Term Meta in
local elab "equal_view_case% " todo:ident self:ident terms:ident a:ident b:ident
    pair:ident seen:ident left:ident right:ident : term => do
  let identify (id : TSyntax `ident) := elabTerm id none
  let todo ← identify todo
  let self ← identify self
  let terms ← identify terms
  let a ← identify a
  let b ← identify b
  let pair ← identify pair
  let seen ← identify seen
  let left ← identify left
  let right ← identify right
  let equation ← mkAppM ``Twin.Body.Kernel.declaration.identical.Equal.expr_loop0.eq_body
    #[todo, self, terms, a, b]
  let some (_, _, rhs) := (← inferType equation).eq? | throwError "expected the expression loop equation"
  let state := rhs.appArg!
  let body := (mkApp2 (rhs.getArg! 4) (mkConst ``Unit.unit) state).headBeta
  let pop ← mkAppM ``Prod.mk #[← mkAppM ``Option.some #[pair], todo]
  let pairBranch := (mkApp (mkApp body.appArg! pop).headBeta.appArg! pair).headBeta
  let insert := (pairBranch.getArg! 4).bindingBody!
  let inserted := (mkApp insert.appArg! seen).headBeta
  let readLeft := (inserted.getArg! 3).bindingBody!
  let store := mkProj ``term.Terms 0 terms
  let readLeft := (mkApp readLeft.appArg! store).headBeta
  let readRight := (mkApp readLeft.appArg! left).headBeta
  let readRight := (mkApp readRight.appArg! store).headBeta
  unless readRight.isAppOf ``MBody.bind do throwError "expected the second node read"
  pure (mkApp readRight.appArg! right).headBeta

private noncomputable def equalViewCase
    (todo : EqualTodo) (self : declaration.identical.Equal) (terms : term.Terms)
    (a b : U32) (pair : U32 × U32)
    (seen : Bool × std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (left right : Option scope_backend.NodeView) :=
  equal_view_case% todo self terms a b pair seen left right

private abbrev EqualReadBases (t : term.Terms) : Prop :=
  FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base ∧
  FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base ∧
  FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base ∧
  FlatBaseOK PageRecordKind.ArcBigUint.record t.scope.nats.base ∧
  FlatBaseOK PageRecordKind.ArcString.record t.scope.strs.base ∧
  FlatBaseOK PageRecordKind.ArcVecU8.record t.scope.byte_arrays.base ∧
  FlatBaseOK PageRecordKind.Univ.record t.u.levels.base

private abbrev EqualLoopState : Unit → Type := fun _ =>
  EqualTodo × declaration.identical.Equal × term.Terms × U32 × U32

private abbrev EqualLoopOut : Unit → Type := fun _ =>
  declaration.identical.Equal ⊕ declaration.identical.Equal

private abbrev equalLoopInvariant : ∀ i, EqualLoopState i → Prop :=
  fun _ x => EqualReadBases x.2.2.1

private abbrev EqualViewPair (left right : Option scope_backend.NodeView) : Prop :=
  ∀ {todo self terms a b pair seen own} {calls : ∀ i, EqualLoopState i → Core pureSignature (EqualLoopOut i)},
    (∀ i x, CoreSpec (MemberAgreement (Out := EqualLoopOut) own equalLoopInvariant i x) (calls i x)) →
    EqualReadBases terms →
    PureReplyAgreement own ((equalViewCase todo self terms a b pair seen left right).evalWith calls
      (equalViewCase todo self terms a b pair seen left right).entry)

private abbrev EqualViewCase (left : Option scope_backend.NodeView) : Prop :=
  ∀ {right}, EqualViewPair left right

-- Reduce the selected pair of views before the agreement proof descends into its binds.
open Lean Elab Tactic Meta in
local elab "select_equal_views" : tactic => withMainContext do
  let goal ← whnfR (← getMainTarget).consumeMData.headBeta
  let core := goal.getAppArgs.back!.consumeMData.headBeta
  unless core.isAppOf ``MBody.evalWith do throwError "expected the expression comparison"
  let rec select (code : Expr) (depth : Nat) : MetaM Expr := do
    let code ← whnfR code
    let depth + 1 := depth | return code
    unless code.isAppOf ``MBody.bind do return code
    let args := code.getAppArgs
    let first ← select args[args.size - 2]! depth
    return mkAppN code.getAppFn (args.set! (args.size - 2) first)
  let code ← select core.getAppArgs[6]! 3
  let entry ← mkAppM ``MBody.entry #[code]
  let eval := mkAppN core.getAppFn ((core.getAppArgs.set! 6 code).set! 7 entry)
  let selected := mkAppN goal.getAppFn (goal.getAppArgs.set! 4 eval)
  replaceMainGoal [← (← getMainGoal).change selected]

set_option hygiene false in
local macro "equal_view_pair" : tactic => `(tactic| (
  intro todo self terms a b pair seen own calls oracle reads
  obtain ⟨packed, extra, args, nats, strs, bytes, levels⟩ := reads
  unfold equalViewCase
  select_equal_views
  transfer_agreement
))

private theorem equalViewNone : EqualViewCase none := by
  intro right
  equal_view_pair

private theorem equalViewSortPair {u v} :
    EqualViewPair (some (.«Sort» u)) (some (.«Sort» v)) := by
  equal_view_pair

private theorem equalViewSortOther {u} :
    EqualViewPair (some (.«Sort» u)) (some (.Bound u)) := by
  equal_view_pair

private theorem equalViewSort {u} : EqualViewCase (some (.«Sort» u)) := by
  intro right
  cases right with
  | none => equal_view_pair
  | some view =>
    cases view
    case «Sort» v => exact equalViewSortPair
    all_goals exact @equalViewSortOther u

private theorem equalViewConstPlain {key otherKey} :
    EqualViewPair (some (.Const key false)) (some (.Const otherKey false)) := by
  equal_view_pair

private theorem equalViewConstPoly {key otherKey} :
    EqualViewPair (some (.Const key true)) (some (.Const otherKey true)) := by
  equal_view_pair

private theorem equalViewConstPlainPoly {key otherKey} :
    EqualViewPair (some (.Const key false)) (some (.Const otherKey true)) := by
  equal_view_pair

private theorem equalViewConstPolyPlain {key otherKey} :
    EqualViewPair (some (.Const key true)) (some (.Const otherKey false)) := by
  equal_view_pair

private theorem equalViewConstOther {key levels} :
    EqualViewPair (some (.Const key levels)) (some (.Bound key)) := by
  equal_view_pair

private theorem equalViewConst {key levels} : EqualViewCase (some (.Const key levels)) := by
  intro right
  cases right with
  | none => equal_view_pair
  | some view =>
    cases view
    case Const otherKey otherLevels =>
      cases levels <;> cases otherLevels
      · exact equalViewConstPlain
      · exact equalViewConstPlainPoly
      · exact equalViewConstPolyPlain
      · exact equalViewConstPoly
    all_goals exact @equalViewConstOther key levels

private theorem equalViewBound {i} : EqualViewCase (some (.Bound i)) := by
  intro right
  equal_view_pair

private theorem equalViewFree {i} : EqualViewCase (some (.Free i)) := by
  intro right
  equal_view_pair

private theorem equalViewApp {a b} : EqualViewCase (some (.App a b)) := by
  intro right
  equal_view_pair

private theorem equalViewLam {a b} : EqualViewCase (some (.Lam a b)) := by
  intro right
  equal_view_pair

private theorem equalViewPi {a b} : EqualViewCase (some (.Pi a b)) := by
  intro right
  equal_view_pair

private theorem equalViewLet {ty val body} : EqualViewCase (some (.Let ty val body)) := by
  intro right
  equal_view_pair

private theorem equalViewProj {key idx expr} : EqualViewCase (some (.Proj key idx expr)) := by
  intro right
  equal_view_pair

private theorem equalViewNat : EqualViewCase (some .Nat) := by
  intro right
  equal_view_pair

private theorem equalViewStr : EqualViewCase (some .Str) := by
  intro right
  equal_view_pair

private theorem equalViewBytes : EqualViewCase (some .ByteArray) := by
  intro right
  equal_view_pair

private theorem equalViewCases (left : Option scope_backend.NodeView) : EqualViewCase left :=
  match left with
  | none => equalViewNone
  | some (.Bound i) => equalViewBound (i := i)
  | some (.Free i) => equalViewFree (i := i)
  | some (.«Sort» u) => equalViewSort (u := u)
  | some (.Const key levels) => equalViewConst (key := key) (levels := levels)
  | some (.App a b) => equalViewApp (a := a) (b := b)
  | some (.Lam a b) => equalViewLam (a := a) (b := b)
  | some (.Pi a b) => equalViewPi (a := a) (b := b)
  | some (.Let ty val body) => equalViewLet (ty := ty) (val := val) (body := body)
  | some (.Proj key idx expr) => equalViewProj (key := key) (idx := idx) (expr := expr)
  | some .Nat => equalViewNat
  | some .Str => equalViewStr
  | some .ByteArray => equalViewBytes

theorem declaration.identical.Equal.expr_loop0_src.agreement
    {todo : alloc.vec.Vec (U32 × U32)} {self : declaration.identical.Equal} {t : term.Terms}
    {a b : U32} {own : Option InputId}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base)
    (args : FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base)
    (nats : FlatBaseOK PageRecordKind.ArcBigUint.record t.scope.nats.base)
    (strs : FlatBaseOK PageRecordKind.ArcString.record t.scope.strs.base)
    (bytes : FlatBaseOK PageRecordKind.ArcVecU8.record t.scope.byte_arrays.base)
    (levels : FlatBaseOK PageRecordKind.Univ.record t.u.levels.base) :
    PureReplyAgreement own ((Twin.Body.Kernel.declaration.identical.Equal.expr_loop0 todo self t a b).eval
      (Twin.Body.Kernel.declaration.identical.Equal.expr_loop0 todo self t a b).entry) := by
  rw [Twin.Body.Kernel.declaration.identical.Equal.expr_loop0.eq_body]
  refine PrefixAgreement.mutual equalLoopInvariant ?_ ⟨packed, extra, args, nats, strs, bytes, levels⟩
  intro i state calls oracle
  cases i
  obtain ⟨todo, self, t, a, b⟩ := state
  apply MemberAgreement.introCore
  intro reads
  have bases := reads
  obtain ⟨packed, extra, args, nats, strs, bytes, levels⟩ := bases
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro popped cursor middle pop legal
  obtain ⟨next, todoNext⟩ := popped
  cases next with
  | none => exact PrefixAgreement.mlift
  | some pair =>
    apply PrefixAgreement.mdite
    · intro same
      exact PrefixAgreement.mcall (oracle _ _) reads
    · intro different
      apply PrefixAgreement.mbind PrefixAgreement.mlift
      intro seen cursor middle insert legal
      apply PrefixAgreement.mdite
      · intro unseen
        apply PrefixAgreement.mbind PrefixAgreement.mlift
        intro store cursor middle deref legal
        have storeValue : (.ok t.scope : Result scope_backend.Storage) = .ok store :=
          (MBody.evalWith_lift_ok deref).1
        have storeEq := Result.ok_injective storeValue
        subst store
        apply PrefixAgreement.mbind
          (PrefixAgreement.membed (scope_backend.Storage.try_view_node_flat_src.agreement packed extra))
        intro left cursor middle inspect legal
        apply PrefixAgreement.mbind PrefixAgreement.mlift
        intro store cursor middle deref legal
        have storeValue : (.ok t.scope : Result scope_backend.Storage) = .ok store :=
          (MBody.evalWith_lift_ok deref).1
        have storeEq := Result.ok_injective storeValue
        subst store
        apply PrefixAgreement.mbind
          (PrefixAgreement.membed (scope_backend.Storage.try_view_node_flat_src.agreement packed extra))
        intro right cursor middle inspect legal
        exact equalViewCases left (todo := todoNext) (self := self) (terms := t)
          (a := a) (b := b) (pair := pair) (seen := seen) (right := right) oracle reads
      · intro seenBefore
        exact PrefixAgreement.mcall (oracle _ _) reads

register_transfer_agreement declaration.identical.Equal.expr_loop0_src.agreement
  for Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr_loop0

theorem declaration.identical.Equal.expr_loop0_src
    {todo : alloc.vec.Vec (U32 × U32)} {self : declaration.identical.Equal} {t : term.Terms}
    {a b : U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : declaration.identical.Equal ⊕ declaration.identical.Equal}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base)
    (args : FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base)
    (nats : FlatBaseOK PageRecordKind.ArcBigUint.record t.scope.nats.base)
    (strs : FlatBaseOK PageRecordKind.ArcString.record t.scope.strs.base)
    (bytes : FlatBaseOK PageRecordKind.ArcVecU8.record t.scope.byte_arrays.base)
    (levels : FlatBaseOK PageRecordKind.Univ.record t.u.levels.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.declaration.identical.Equal.expr_loop0 todo self t a b).eval
      (Twin.Body.Kernel.declaration.identical.Equal.expr_loop0 todo self t a b).entry q = .ok (r, rest)) :
    declaration.identical.Equal.expr_loop0 todo self t a b = .ok r :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.declaration.identical.Equal.expr_loop0.recovers todo self t a b)
    (declaration.identical.Equal.expr_loop0_src.agreement packed extra args nats strs bytes levels) run legal

end Leap.Host.Transfer

-- The wrapper instantiates agreement on its whole initialized expression worklist.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.expr_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.expr
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.0.6.0" "1.1.0.0"

-- Agreement follows the name and parameter checks before the expression loop.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Equal.signature_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Equal.signature
  with "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.0.4.0" "1.0.0.5.0" "1.0.0.6.0" "1.0.1.0.0"
