module

public import LeapRefinement.Transfer.Twin.ProjectionReplay
meta import LeapRefinement.Transfer.Derive

/-! Source equations for nested-key comparison and the reads that it shares. -/

public section

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.level_args_at_loop_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at_loop
  with "0.2.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.level_args_at_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_at
  with "0.2.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.const_universe_args_from_packed_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args_from_packed
  with "0.2.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.const_universe_args_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args
  with "0.0.0" "0.2.0"

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms
open Leap.Host.Generated (PageRecordKind)

private abbrev NestedKeyInput :=
  scope_backend.Storage × verified_arena.Arena level_ast.Univ × U32 × U32

private abbrev NestedKeyMember :=
  MBody pureSignature Unit (Function.const Unit NestedKeyInput) (Function.const Unit Bool)

private abbrev NestedKeyDispatch := (U32 × U32 × U32 × U32) ⊕ Bool

open Lean Meta Elab Term in
local elab "nested_key_dispatch " inputTerm:term:max apartTerm:term:max
    leftTerm:term:max rightTerm:term:max : term => do
  let input ← elabTermEnsuringType inputTerm (mkConst ``NestedKeyInput)
  let rest := mkProj ``Prod 1 input
  let pair := mkProj ``Prod 1 rest
  let first := mkProj ``Prod 0 pair
  let second := mkProj ``Prod 1 pair
  let apart ← elabTermEnsuringType apartTerm (← mkAppM ``Ne #[first, second])
  let left ← elabTermEnsuringType leftTerm (mkConst ``scope_backend.NodeView)
  let right ← elabTermEnsuringType rightTerm (mkConst ``scope_backend.NodeView)
  let eqTerm := mkAppN (mkConst ``Twin.Body.Kernel.nested_key.same_key.eq_body)
    #[mkProj ``Prod 0 input, mkProj ``Prod 0 rest, first, second]
  let some (_, _, body) := (← inferType eqTerm).eq? | throwError "expected nested key body equation"
  unless body.isAppOf ``Body.mutual do throwError "expected nested key mutual body"
  let member := (mkApp2 body.getAppArgs[4]! (mkConst ``Unit.unit) input).headBeta
  unless member.isAppOf ``dite do throwError "expected nested key entry test"
  let readLeft := (mkApp member.appArg! apart).headBeta
  unless readLeft.isAppOf ``MBody.bind do throwError "expected first nested key read"
  let readRight := (mkApp readLeft.appArg! left).headBeta
  unless readRight.isAppOf ``MBody.bind do throwError "expected second nested key read"
  let dispatch := (mkApp readRight.appArg! right).headBeta
  unless dispatch.isAppOf ``MBody.bind do throwError "expected nested key dispatch bind"
  return dispatch.getAppArgs[dispatch.getAppNumArgs - 2]!

-- The dispatch runs after both node reads and before the recursive continuation.
private noncomputable def nestedKeyDispatch (state : NestedKeyInput) (apart : state.2.2.1 ≠ state.2.2.2)
    (lhs rhs : scope_backend.NodeView) : NestedKeyMember NestedKeyDispatch :=
  nested_key_dispatch state apart lhs rhs

private def NestedKeyBacking (input : NestedKeyInput) : Prop :=
  FlatBaseOK PageRecordKind.PackedNode.record input.1.packed.base ∧
  FlatBaseOK PageRecordKind.ArrayU322.record input.1.extra.base ∧
  FlatBaseOK PageRecordKind.U32.record input.1.level_args.base ∧
  FlatBaseOK PageRecordKind.ArcBigUint.record input.1.nats.base ∧
  FlatBaseOK PageRecordKind.ArcString.record input.1.strs.base ∧
  FlatBaseOK PageRecordKind.ArcVecU8.record input.1.byte_arrays.base ∧
  FlatBaseOK PageRecordKind.Univ.record input.2.1.base

private abbrev NestedKeyCase (lhs : scope_backend.NodeView) : Prop :=
  ∀ {own : Option InputId} (input : NestedKeyInput) (apart : input.2.2.1 ≠ input.2.2.2)
    (rhs : scope_backend.NodeView) (calls : Unit → NestedKeyInput → Core pureSignature Bool),
    (∀ i state, CoreSpec (MemberAgreement (Out := Function.const Unit Bool) own (Function.const Unit NestedKeyBacking) i state)
      (calls i state)) →
    NestedKeyBacking input →
    PureReplyAgreement own ((nestedKeyDispatch input apart lhs rhs).evalWith calls
      (nestedKeyDispatch input apart lhs rhs).entry)

private noncomputable def nestedKeyFallback (input : NestedKeyInput) : NestedKeyMember NestedKeyDispatch :=
  (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.nodes_equal input.1 input.2.2.1 input.2.2.2)).bind
    fun equal => MBody.lift (ok (.inr equal))

private theorem nestedKeyFallbackAgreement {own : Option InputId} {input : NestedKeyInput}
    {calls : Unit → NestedKeyInput → Core pureSignature Bool}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record input.1.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record input.1.extra.base)
    (levels : FlatBaseOK PageRecordKind.U32.record input.1.level_args.base)
    (nats : FlatBaseOK PageRecordKind.ArcBigUint.record input.1.nats.base)
    (strs : FlatBaseOK PageRecordKind.ArcString.record input.1.strs.base)
    (bytes : FlatBaseOK PageRecordKind.ArcVecU8.record input.1.byte_arrays.base) :
    PureReplyAgreement own ((nestedKeyFallback input).evalWith calls (nestedKeyFallback input).entry) := by
  unfold nestedKeyFallback
  refine PrefixAgreement.mbind (PrefixAgreement.membed
    (scope_backend.Storage.nodes_equal_flat_src.agreement packed extra levels nats strs bytes)) ?_
  intros
  exact PrefixAgreement.mlift

private theorem nestedKeyBound (index : U32) : NestedKeyCase (.Bound index) := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  unfold nestedKeyDispatch
  transfer_agreement

private theorem nestedKeyFree (index : U32) : NestedKeyCase (.Free index) := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  unfold nestedKeyDispatch
  transfer_agreement

private theorem nestedKeySort (level : U32) : NestedKeyCase (.«Sort» level) := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  cases rhs
  case «Sort» =>
    unfold nestedKeyDispatch
    transfer_agreement
  all_goals exact nestedKeyFallbackAgreement packed extra levels nats strs bytes

private theorem nestedKeyConst (nameKey : U32) (empty : Bool) : NestedKeyCase (.Const nameKey empty) := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  cases rhs
  case Const =>
    unfold nestedKeyDispatch
    transfer_agreement
  all_goals exact nestedKeyFallbackAgreement packed extra levels nats strs bytes

private theorem nestedKeyApp (fn : U32) (arg : U32) : NestedKeyCase (.App fn arg) := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  cases rhs
  case App =>
    unfold nestedKeyDispatch
    transfer_agreement
  all_goals exact nestedKeyFallbackAgreement packed extra levels nats strs bytes

private theorem nestedKeyLam (domain : U32) (body : U32) : NestedKeyCase (.Lam domain body) := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  cases rhs
  case Lam =>
    unfold nestedKeyDispatch
    transfer_agreement
  all_goals exact nestedKeyFallbackAgreement packed extra levels nats strs bytes

private theorem nestedKeyPi (domain : U32) (body : U32) : NestedKeyCase (.Pi domain body) := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  cases rhs
  case Pi =>
    unfold nestedKeyDispatch
    transfer_agreement
  all_goals exact nestedKeyFallbackAgreement packed extra levels nats strs bytes

private theorem nestedKeyCallAgreement {own : Option InputId} {input : NestedKeyInput}
    {calls : Unit → NestedKeyInput → Core pureSignature Bool}
    (oracle : ∀ i state, CoreSpec
      (MemberAgreement (Out := Function.const Unit Bool) own (Function.const Unit NestedKeyBacking) i state)
      (calls i state)) (backing : NestedKeyBacking input) (lhs rhs : U32) :
    let call : NestedKeyMember Bool := MBody.call () (input.1, input.2.1, lhs, rhs)
    PureReplyAgreement own (call.evalWith calls call.entry) :=
  PrefixAgreement.mcall (oracle () (input.1, input.2.1, lhs, rhs)) backing

private theorem nestedKeyLet (type : U32) (value : U32) (body : U32) : NestedKeyCase (.Let type value body) := by
  intro own input apart rhs calls oracle backing
  have backingFields := backing
  rcases backingFields with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  cases rhs
  case Let rhsType rhsValue rhsBody =>
    unfold nestedKeyDispatch
    refine PrefixAgreement.mbind (nestedKeyCallAgreement oracle backing type rhsType) ?_
    intro typesEqual
    iterate 4 intro
    refine PrefixAgreement.mdite (fun equal => ?_) (fun different => PrefixAgreement.mlift)
    refine PrefixAgreement.mbind (nestedKeyCallAgreement oracle backing value rhsValue) ?_
    intro valuesEqual
    iterate 4 intro
    refine PrefixAgreement.mdite (fun equal => ?_) (fun different => PrefixAgreement.mlift)
    refine PrefixAgreement.mbind (nestedKeyCallAgreement oracle backing body rhsBody) ?_
    intros
    exact PrefixAgreement.mlift
  all_goals exact nestedKeyFallbackAgreement packed extra levels nats strs bytes

private theorem nestedKeyProj (nameKey : U32) (index : U32) (target : U32) : NestedKeyCase (.Proj nameKey index target) := by
  intro own input apart rhs calls oracle backing
  have backingFields := backing
  rcases backingFields with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  cases rhs
  case Proj rhsName rhsIndex rhsTarget =>
    unfold nestedKeyDispatch
    refine PrefixAgreement.mdite (fun equal => ?_) (fun different => PrefixAgreement.mlift)
    refine PrefixAgreement.mdite (fun equal => ?_) (fun different => PrefixAgreement.mlift)
    refine PrefixAgreement.mbind (nestedKeyCallAgreement oracle backing target rhsTarget) ?_
    intros
    exact PrefixAgreement.mlift
  all_goals exact nestedKeyFallbackAgreement packed extra levels nats strs bytes

private theorem nestedKeyNat : NestedKeyCase .Nat := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  unfold nestedKeyDispatch
  transfer_agreement

private theorem nestedKeyStr : NestedKeyCase .Str := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  unfold nestedKeyDispatch
  transfer_agreement

private theorem nestedKeyBytes : NestedKeyCase .ByteArray := by
  intro own input apart rhs calls oracle backing
  rcases backing with ⟨packed, extra, levels, nats, strs, bytes, univ⟩
  unfold nestedKeyDispatch
  transfer_agreement

private theorem nestedKeyCases (lhs : scope_backend.NodeView) : NestedKeyCase lhs := by
  cases lhs with
  | Bound index => exact nestedKeyBound index
  | Free index => exact nestedKeyFree index
  | «Sort» level => exact nestedKeySort level
  | Const nameKey empty => exact nestedKeyConst nameKey empty
  | App fn arg => exact nestedKeyApp fn arg
  | Lam domain body => exact nestedKeyLam domain body
  | Pi domain body => exact nestedKeyPi domain body
  | Let type value body => exact nestedKeyLet type value body
  | Proj nameKey index target => exact nestedKeyProj nameKey index target
  | Nat => exact nestedKeyNat
  | Str => exact nestedKeyStr
  | ByteArray => exact nestedKeyBytes

theorem nested_key.same_key_src.agreement {storage1 : scope_backend.Storage}
    {levels : verified_arena.Arena level_ast.Univ} {a b : U32} {own : Option InputId}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record storage1.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record storage1.extra.base)
    (levelArgs : FlatBaseOK PageRecordKind.U32.record storage1.level_args.base)
    (nats : FlatBaseOK PageRecordKind.ArcBigUint.record storage1.nats.base)
    (strs : FlatBaseOK PageRecordKind.ArcString.record storage1.strs.base)
    (bytes : FlatBaseOK PageRecordKind.ArcVecU8.record storage1.byte_arrays.base)
    (univ : FlatBaseOK PageRecordKind.Univ.record levels.base) :
    PureReplyAgreement own ((Twin.Body.Kernel.nested_key.same_key storage1 levels a b).eval
      (Twin.Body.Kernel.nested_key.same_key storage1 levels a b).entry) := by
  rw [Twin.Body.Kernel.nested_key.same_key.eq_body]
  refine PrefixAgreement.mutual (Function.const Unit NestedKeyBacking) ?_
    ⟨packed, extra, levelArgs, nats, strs, bytes, univ⟩
  intro member input
  cases member
  intro calls oracle
  refine MemberAgreement.introCore fun backing => ?_
  refine PrefixAgreement.mdite (fun equal => PrefixAgreement.mlift) ?_
  intro apart
  refine PrefixAgreement.mbind (PrefixAgreement.membed
    (scope_backend.Storage.view_node_flat_src.agreement backing.1 backing.2.1)) ?_
  intro left
  iterate 4 intro
  refine PrefixAgreement.mbind (PrefixAgreement.membed
    (scope_backend.Storage.view_node_flat_src.agreement backing.1 backing.2.1)) ?_
  intro right
  iterate 4 intro
  refine PrefixAgreement.mbind (nestedKeyCases left input apart right calls oracle backing) ?_
  intro selected
  iterate 4 intro
  cases selected with
  | inr result => exact PrefixAgreement.mlift
  | inl pair =>
    refine PrefixAgreement.mbind (nestedKeyCallAgreement oracle backing pair.1 pair.2.2.1) ?_
    intro firstEqual
    iterate 4 intro
    refine PrefixAgreement.mdite (fun equal => ?_) (fun different => PrefixAgreement.mlift)
    exact nestedKeyCallAgreement oracle backing pair.2.1 pair.2.2.2

/-- A returning comparison of nested keys agrees with the source comparison. -/
theorem nested_key.same_key_src {storage1 : scope_backend.Storage}
    {levels : verified_arena.Arena level_ast.Univ} {a b : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record storage1.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record storage1.extra.base)
    (levelArgs : FlatBaseOK PageRecordKind.U32.record storage1.level_args.base)
    (nats : FlatBaseOK PageRecordKind.ArcBigUint.record storage1.nats.base)
    (strs : FlatBaseOK PageRecordKind.ArcString.record storage1.strs.base)
    (bytes : FlatBaseOK PageRecordKind.ArcVecU8.record storage1.byte_arrays.base)
    (univ : FlatBaseOK PageRecordKind.Univ.record levels.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nested_key.same_key storage1 levels a b).eval
      (Twin.Body.Kernel.nested_key.same_key storage1 levels a b).entry q = ok (r, rest)) :
    nested_key.same_key storage1 levels a b = ok r :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.nested_key.same_key.recovers storage1 levels a b)
    (nested_key.same_key_src.agreement packed extra levelArgs nats strs bytes univ) run legal

end Leap.Host.Transfer


register_transfer_agreement Leap.Host.Transfer.nested_key.same_key_src.agreement
  for Leap.Host.Twin.Body.Kernel.nested_key.same_key

-- The term wrapper instantiates agreement on its storage and levels.
derive_transfer_source Leap.Host.Transfer.term.Terms.same_nested_key_src
  from Leap.Host.Twin.Body.Kernel.term.Terms.same_nested_key
  with "0.0.0.0" "0.0.1.0" "0.0.2.0" "0.0.4.0" "0.0.5.0" "0.0.6.0" "0.1.0.0"

-- Agreement checks the inner prefix loop and its recursive calls.
derive_transfer_source Leap.Host.Transfer.inductive.Nested.has_own_prefix_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.inductive.Nested.has_own_prefix_loop0_loop0
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.0.6.0" "1.1.0.0"

-- Agreement follows comparison through the captured term store.
derive_transfer_source Leap.Host.Transfer.inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool.call_mut_src
  from Leap.Host.Twin.Body.Kernel.inductive.Nested.replace_uncached.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared0PairU32U32Bool.call_mut
  with "0.0.0.0.0" "0.0.0.1.0" "0.0.0.2.0" "0.0.0.4.0" "0.0.0.5.0" "0.0.0.6.0" "0.0.1.0.0"

-- The lookup loop instantiates agreement at every key comparison.
derive_transfer_source Leap.Host.Transfer.inductive.find_nested_key_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.find_nested_key_loop
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.0.6.0" "1.1.0.0"

-- Agreement composes the inner prefix loop with the outer iteration.
derive_transfer_source Leap.Host.Transfer.inductive.Nested.has_own_prefix_loop0_src
  from Leap.Host.Twin.Body.Kernel.inductive.Nested.has_own_prefix_loop0
  with "3.0.0.0" "3.0.1.0" "3.0.2.0" "3.0.4.0" "3.0.5.0" "3.0.6.0" "3.1.0.0"

-- The lookup wrapper instantiates the loop agreement.
derive_transfer_source Leap.Host.Transfer.inductive.find_nested_key_src
  from Leap.Host.Twin.Body.Kernel.inductive.find_nested_key
  with "1.0.0.0" "1.0.1.0" "1.0.2.0" "1.0.4.0" "1.0.5.0" "1.0.6.0" "1.1.0.0"

-- The prefix wrapper instantiates the outer loop agreement.
derive_transfer_source Leap.Host.Transfer.inductive.Nested.has_own_prefix_src
  from Leap.Host.Twin.Body.Kernel.inductive.Nested.has_own_prefix
  with "0.0.0.0" "0.0.1.0" "0.0.2.0" "0.0.4.0" "0.0.5.0" "0.0.6.0" "0.1.0.0"

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Fixpoint

private abbrev ConstructorOriginState :=
  inductive.Nested × parse.Input × U32 × U32 × U32 × U32 × Usize

/-- A returning constructor-origin loop agrees with the source lookup and retains the fallback at exhaustion. -/
theorem inductive.Nested.constructor_origin_loop_src
    {self : inductive.Nested} {input : parse.Input}
    {key position fallback fallbackPosition : U32} {index : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : U32 × U32}
    (flat : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.constructor_origin_loop
      self input key position fallback fallbackPosition index).eval
      (Twin.Body.Kernel.inductive.Nested.constructor_origin_loop
        self input key position fallback fallbackPosition index).entry q = ok (out, rest)) :
    inductive.Nested.constructor_origin_loop self input key position fallback fallbackPosition index = ok out := by
  rw [Twin.Body.Kernel.inductive.Nested.constructor_origin_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : ConstructorOriginState) q (out : U32 × U32) (_ : Cursor pureSignature) =>
      (∀ fm, p.2.1.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
      AllReplies (LegalReply pureClosures own) q →
      inductive.Nested.constructor_origin_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = ok out)
    _ ?_ () (self, input, key, position, fallback, fallbackPosition, index) q out rest run flat legal
  intro _ ⟨self, input, key, position, fallback, fallbackPosition, index⟩ calls ih cursor out tail run flat legal
  obtain ⟨step, mid, stepRun, run⟩ := MBody.evalWith_bind_ok run
  rw [inductive.Nested.constructor_origin_loop.eq_def]
  dsimp only
  by_cases inRange : index < self.ctor_mapping.len
  · replace stepRun := (evalWith_dite_pos inRange).symm.trans stepRun
    rw [ite_eq_left inRange]
    obtain ⟨⟨auxiliary, original, unused⟩, indexed, stepRun⟩ := bind_lift_ok stepRun
    rw [indexed, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨selected, after, selectRun, advance⟩ := MBody.evalWith_bind_ok stepRun
    by_cases matching : auxiliary = key
    · replace selectRun := (evalWith_dite_pos matching).symm.trans selectRun
      rw [ite_eq_left matching]
      obtain ⟨map, mapEq, selectRun⟩ := bind_lift_ok selectRun
      have mapIs : map = input.env.decls.deref := (Result.ok_injective mapEq).symm
      subst map
      rw [mapEq, bind_ok]
      obtain ⟨declaration, getTail, getRun, selectRun⟩ := bind_body_ok selectRun
      rw [Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl flat legal getRun, bind_ok]
      obtain ⟨selectEq, cursorEq⟩ := MBody.evalWith_lift_ok selectRun
      rw [selectEq, bind_ok]
      obtain ⟨_, getPrefix⟩ := body_prefix _ _ getRun
      have legalAfter : AllReplies (LegalReply pureClosures own) after :=
        cursorEq.symm ▸ allReplies_suffix (getPrefix ▸ legal)
      have sameInput : ∀ next, selected = .inl next → next = input := by
        intro next isInput
        subst selected
        obtain ⟨result, _, packed⟩ := bind_eq_ok selectEq
        cases result with
        | inl _ => exact (Sum.inl.inj (Result.ok_injective packed)).symm
        | inr result =>
          have impossible : Sum.inr result = Sum.inl next := Result.ok_injective packed
          cases impossible
      obtain ⟨advanceEq, rfl⟩ := MBody.evalWith_lift_ok advance
      rw [advanceEq, bind_ok]
      cases selected with
      | inl next =>
        have same := sameInput next rfl
        subst next
        obtain ⟨index1, _, advanced⟩ := bind_eq_ok advanceEq
        cases Result.ok_injective advanced
        exact ih () (self, input, key, position, fallback, fallbackPosition, index1) _ _ _
          (MBody.evalWith_call_ok run) flat legalAfter
      | inr result =>
        cases Result.ok_injective advanceEq
        exact (MBody.evalWith_lift_ok run).1
    · replace selectRun := (evalWith_dite_neg matching).symm.trans selectRun
      rw [ite_eq_right matching, bind_ok]
      obtain ⟨selectEq, rfl⟩ := MBody.evalWith_lift_ok selectRun
      cases Result.ok_injective selectEq
      obtain ⟨advanceEq, rfl⟩ := MBody.evalWith_lift_ok advance
      rw [advanceEq, bind_ok]
      obtain ⟨index1, _, advanced⟩ := bind_eq_ok advanceEq
      cases Result.ok_injective advanced
      exact ih () (self, input, key, position, fallback, fallbackPosition, index1) _ _ _
        (MBody.evalWith_call_ok run) flat legal
  · replace stepRun := (evalWith_dite_neg inRange).symm.trans stepRun
    rw [ite_eq_right inRange, bind_ok]
    obtain ⟨stepEq, _⟩ := MBody.evalWith_lift_ok stepRun
    cases Result.ok_injective stepEq
    exact (MBody.evalWith_lift_ok run).1

/-- The constructor-origin lookup starts at zero with the original pair as its fallback. -/
theorem inductive.Nested.constructor_origin_src
    {self : inductive.Nested} {input : parse.Input} {origin : U32 × U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : U32 × U32}
    (flat : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.constructor_origin self input origin).eval
      (Twin.Body.Kernel.inductive.Nested.constructor_origin self input origin).entry q = ok (out, rest)) :
    inductive.Nested.constructor_origin self input origin = ok out := by
  rcases origin with ⟨key, position⟩
  rw [Twin.Body.Kernel.inductive.Nested.constructor_origin.eq_body] at run
  exact inductive.Nested.constructor_origin_loop_src flat legal run

private abbrev SourceErrorState :=
  inductive.Nested × parse.Input ×
    (std.collections.hash.map.HashMap U32 (Option U32) rustc_hash.FxBuildHasher alloc.alloc.Global) ×
    error.LocalContext × Usize

/-- A returning `source_error_loop2` run agrees with the source walk over `context.locals`: it rewrites each
declaration's binder origin through `constructor_origin` and its binder through the recorded `origins`, and
recurses on the updated context at the next index, returning the context at exhaustion. -/
theorem inductive.Nested.source_error_loop2_src
    {n : inductive.Nested} {input : parse.Input}
    {origins : std.collections.hash.map.HashMap U32 (Option U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {context : error.LocalContext} {index : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : error.LocalContext}
    (flat : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.source_error_loop2 n input origins context index).eval
      (Twin.Body.Kernel.inductive.Nested.source_error_loop2 n input origins context index).entry q =
        ok (out, rest)) :
    inductive.Nested.source_error_loop2 n input origins context index = ok out := by
  rw [Twin.Body.Kernel.inductive.Nested.source_error_loop2.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : SourceErrorState) q (out : error.LocalContext) (_ : Cursor pureSignature) =>
      (∀ fm, p.2.1.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
      AllReplies (LegalReply pureClosures own) q →
      inductive.Nested.source_error_loop2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out)
    _ ?_ () (n, input, origins, context, index) q out rest run flat legal
  intro _ ⟨n, input, origins, context, index⟩ calls ih cursor out tail run flat legal
  rw [inductive.Nested.source_error_loop2.eq_def]
  dsimp only
  by_cases inRange : index < context.locals.len
  · replace run := (evalWith_dite_pos inRange).symm.trans run
    rw [ite_eq_left inRange]
    obtain ⟨ld, hld, run⟩ := bind_lift_ok run
    rw [hld, bind_ok]
    dsimp only at run ⊢
    cases hbo : ld.binder_origin with
    | none =>
      rw [hbo] at run
      dsimp only at ⊢
      obtain ⟨v, hv, run⟩ := bind_lift_ok run
      rw [hv, bind_ok]
      obtain ⟨ld1, hld1, run⟩ := bind_lift_ok run
      rw [hld1, bind_ok]
      obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
      rw [hv1, bind_ok]
      obtain ⟨index1, hidx, run⟩ := bind_lift_ok run
      rw [hidx, bind_ok]
      exact ih () (n, input, origins, { context with locals := v1 }, index1) _ _ _
        (MBody.evalWith_call_ok run) flat legal
    | some val =>
      rw [hbo] at run
      dsimp only at ⊢
      obtain ⟨s', midS, sRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨p_1, midP, hp, sRun⟩ := bind_body_ok sRun
      have hp' : inductive.Nested.constructor_origin n input val = ok p_1 :=
        inductive.Nested.constructor_origin_src flat legal hp
      obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
      have legalAfter : AllReplies (LegalReply pureClosures own) midP := by
        rw [hpre] at legal; exact allReplies_suffix legal
      obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok sRun
      have legalS : AllReplies (LegalReply pureClosures own) midS := hmid ▸ legalAfter
      rw [hp', bind_ok]
      rw [hv, bind_ok]
      obtain ⟨ld1, hld1, run⟩ := bind_lift_ok run
      rw [hld1, bind_ok]
      obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
      rw [hv1, bind_ok]
      obtain ⟨index1, hidx, run⟩ := bind_lift_ok run
      rw [hidx, bind_ok]
      exact ih () (n, input, origins, { context with locals := v1 }, index1) _ _ _
        (MBody.evalWith_call_ok run) flat legalS
  · replace run := (evalWith_dite_neg inRange).symm.trans run
    rw [ite_eq_right inRange]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning `source_error_loop3` run agrees with the source walk over `lc.bound`: it rewrites each
declaration's binder origin through `constructor_origin` and its binder through the recorded `origins`, and
recurses on the updated context at the next index, returning the context at exhaustion. -/
theorem inductive.Nested.source_error_loop3_src
    {n : inductive.Nested} {input : parse.Input}
    {origins : std.collections.hash.map.HashMap U32 (Option U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {lc : error.LocalContext} {index : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : error.LocalContext}
    (flat : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.source_error_loop3 n input origins lc index).eval
      (Twin.Body.Kernel.inductive.Nested.source_error_loop3 n input origins lc index).entry q =
        ok (out, rest)) :
    inductive.Nested.source_error_loop3 n input origins lc index = ok out := by
  rw [Twin.Body.Kernel.inductive.Nested.source_error_loop3.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : SourceErrorState) q (out : error.LocalContext) (_ : Cursor pureSignature) =>
      (∀ fm, p.2.1.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
      AllReplies (LegalReply pureClosures own) q →
      inductive.Nested.source_error_loop3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out)
    _ ?_ () (n, input, origins, lc, index) q out rest run flat legal
  intro _ ⟨n, input, origins, lc, index⟩ calls ih cursor out tail run flat legal
  rw [inductive.Nested.source_error_loop3.eq_def]
  dsimp only
  by_cases inRange : index < lc.bound.len
  · replace run := (evalWith_dite_pos inRange).symm.trans run
    rw [ite_eq_left inRange]
    obtain ⟨ld, hld, run⟩ := bind_lift_ok run
    rw [hld, bind_ok]
    dsimp only at run ⊢
    cases hbo : ld.binder_origin with
    | none =>
      rw [hbo] at run
      dsimp only at ⊢
      obtain ⟨v, hv, run⟩ := bind_lift_ok run
      rw [hv, bind_ok]
      obtain ⟨ld1, hld1, run⟩ := bind_lift_ok run
      rw [hld1, bind_ok]
      obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
      rw [hv1, bind_ok]
      obtain ⟨index1, hidx, run⟩ := bind_lift_ok run
      rw [hidx, bind_ok]
      exact ih () (n, input, origins, { lc with bound := v1 }, index1) _ _ _
        (MBody.evalWith_call_ok run) flat legal
    | some val =>
      rw [hbo] at run
      dsimp only at ⊢
      obtain ⟨s', midS, sRun, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨p_1, midP, hp, sRun⟩ := bind_body_ok sRun
      have hp' : inductive.Nested.constructor_origin n input val = ok p_1 :=
        inductive.Nested.constructor_origin_src flat legal hp
      obtain ⟨pre, hpre⟩ := body_prefix _ _ hp
      have legalAfter : AllReplies (LegalReply pureClosures own) midP := by
        rw [hpre] at legal; exact allReplies_suffix legal
      obtain ⟨hv, hmid⟩ := MBody.evalWith_lift_ok sRun
      have legalS : AllReplies (LegalReply pureClosures own) midS := hmid ▸ legalAfter
      rw [hp', bind_ok]
      rw [hv, bind_ok]
      obtain ⟨ld1, hld1, run⟩ := bind_lift_ok run
      rw [hld1, bind_ok]
      obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
      rw [hv1, bind_ok]
      obtain ⟨index1, hidx, run⟩ := bind_lift_ok run
      rw [hidx, bind_ok]
      exact ih () (n, input, origins, { lc with bound := v1 }, index1) _ _ _
        (MBody.evalWith_call_ok run) flat legalS
  · replace run := (evalWith_dite_neg inRange).symm.trans run
    rw [ite_eq_right inRange]
    exact (MBody.evalWith_lift_ok run).1

end Leap.Host.Transfer
