module

public import LeapRefinement.Transfer.Twin.FixedInputReplay
public import LeapRefinement.Transfer.Twin.NestedKeyReplay
meta import LeapRefinement.Transfer.Derive

/-! Source equations for loops whose page reads retain an input base or a closure capture. -/

public section

-- The name loop transports the fixed input name arena across each step.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.name_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.name_loop
  with "2.3.0"

-- The wrapper instantiates name-loop agreement on the environment.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.name_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.name
  with "1.3.0"

-- The iterator transport preserves the projected capture at each step.
derive_transfer_source Leap.Host.Transfer.StdModel.any.i1321165747_src
  from Leap.Host.Twin.Body.StdModel.any.i1321165747.LeapRefinement.Host.Twin.Bodies.L004_1
  with "1.0.1.0.0"

-- The iterator transport preserves the projected capture at each step.
derive_transfer_source Leap.Host.Transfer.StdModel.any.i1755419342_src
  from Leap.Host.Twin.Body.StdModel.any.i1755419342.LeapRefinement.Host.Twin.Bodies.L004_2
  with "1.0.0.0"

-- The iterator transport preserves the projected capture at each step.
derive_transfer_source Leap.Host.Transfer.StdModel.any.i3142245353_src
  from Leap.Host.Twin.Body.StdModel.any.i3142245353.LeapRefinement.Host.Twin.Bodies.L022_0
  with "1.0.0.0"

-- The iterator transport preserves the projected capture at each step.
derive_transfer_source Leap.Host.Transfer.StdModel.find.i3007632758_src
  from Leap.Host.Twin.Body.StdModel.find.i3007632758.LeapRefinement.Host.Twin.Bodies.L004_2
  with "1.0.0.0"

-- The level loop combines level and name agreement at each step.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.level_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.level_loop
  with "2.1.0.0" "3.3.0"

-- The wrapper instantiates level-loop agreement on the two stores.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.level_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.level
  with "1.1.0.0" "2.3.0"

-- Agreement follows the annotation loop and the reads in its recursive calls.
derive_transfer_source Leap.Host.Transfer.inductive.unannotated_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.unannotated_loop
  with "0.0.0.0" "0.0.1.0"

-- Agreement follows levels and names in a constant-argument expression.
derive_transfer_source Leap.Host.Transfer.declaration.identical.Fingerprints.constant_expr_loop_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr_loop
  with "2.0.1.0.0" "2.1.3.0"

-- The independence loop carries the input term arenas through its recursive calls.
derive_transfer_source Leap.Host.Transfer.inductive.independent_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.independent_loop
  with "1.0.0.0" "1.0.1.0" "1.0.6.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.polymorphic_at_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.polymorphic_at
  with "0.0.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.StorageView.view_node_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.view_node
  with "0.0.0.0" "0.0.1.0"

derive_transfer_source Leap.Host.Transfer.verified_level_scope.allowed_flat_src
  from Leap.Host.Twin.Body.Kernel.verified_level_scope.allowed
  with "0.0"

derive_transfer_source Leap.Host.Transfer.term.Universes.level_allowed_flat_src
  from Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed
  with "0.0.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.StorageView.polymorphic_at_flat_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.StorageView.polymorphic_at
  with "0.0.0.0"

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Fixpoint
open Leap.Host.Generated (PageRecordKind)

private abbrev ReorderJobs :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev ReorderIter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter parse.Job)

private abbrev ReorderVec := alloc.vec.Vec U32

private abbrev ReorderEdges := alloc.vec.Vec (U32 × U32)

private abbrev ReorderView := scope_backend.StorageView

private abbrev ReorderOwner := node_memo.NodeMemo U32

private abbrev ReorderState :=
  ReorderVec × term.Terms × Usize × ReorderJobs × ReorderView × ReorderOwner × ReorderVec ×
    ReorderVec × ReorderVec × ReorderEdges × Usize × parse.Job × ReorderIter × Usize × U32 × U32 × U32 ×
    scope_backend.Storage

private abbrev ReorderOutput :=
  ReorderView × ReorderOwner × ReorderVec × ReorderVec × ReorderVec × ReorderEdges × ReorderVec

private abbrev ReorderChoice :=
  (ReorderVec × ReorderVec × ReorderVec × ReorderEdges × ReorderVec) ⊕
    (term.Terms × Usize × ReorderJobs × ReorderView × ReorderOwner × ReorderVec × ReorderVec ×
      ReorderVec × ReorderEdges × ReorderVec × Usize × parse.Job × ReorderIter × Usize × U32 × U32 × U32 ×
      scope_backend.Storage)

private abbrev ReorderMember :=
  MBody pureSignature Unit (fun _ => ReorderState) (fun _ => ReorderOutput)

private def ReorderBacking (sv : ReorderView) : Prop :=
  FlatBaseOK PageRecordKind.PackedNode.record sv.storage.packed.base ∧
  FlatBaseOK PageRecordKind.ArrayU322.record sv.storage.extra.base

open Lean Meta Elab Term in
local elab "reorder_jobs_choice " stateTerm:term:max todoTerm:term:max keyTerm:term:max
    indexTerm:term:max prevTerm:term:max : term => do
  let state ← elabTermEnsuringType stateTerm (mkConst ``ReorderState)
  let todo ← elabTermEnsuringType todoTerm (mkConst ``ReorderVec)
  let key ← elabTermEnsuringType keyTerm (mkConst ``U32)
  let index ← elabTermEnsuringType indexTerm (mkConst ``Usize)
  let prev ← elabTermEnsuringType prevTerm (mkConst ``U32)
  let mut args := #[]
  let mut tail := state
  for _ in [:17] do
    args := args.push (mkProj ``Prod 0 tail)
    tail := mkProj ``Prod 1 tail
  let eqTerm := mkAppN (mkConst ``Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0.eq_body) (args.push tail)
  let some (_, _, body) := (← inferType eqTerm).eq? | throwError "expected job loop equation"
  unless body.isAppOf ``Body.mutual do throwError "expected job loop"
  let member := (mkApp2 body.getAppArgs[4]! (mkConst ``Unit.unit) state).headBeta
  let someKey ← mkAppM ``Option.some #[key]
  let popped ← mkAppM ``Prod.mk #[someKey, todo]
  let dispatch := (mkApp member.appArg! popped).headBeta
  unless dispatch.isAppOf ``Option.casesOn do throwError "expected worklist dispatch"
  let cast := (mkApp dispatch.appArg! key).headBeta
  let lookup := (mkApp cast.appArg! index).headBeta
  let subtract := (mkApp lookup.appArg! prev).headBeta
  let choice := (mkApp subtract.appArg! prev).headBeta
  unless choice.isAppOf ``MBody.bind do throwError "expected job loop dispatch bind"
  return choice.appFn!.appArg!

private noncomputable def reorderChoice (p : ReorderState) (todo : ReorderVec) (key : U32)
    (index : Usize) (prev : U32) : ReorderMember ReorderChoice :=
  reorder_jobs_choice p todo key index prev

private theorem reorderChoiceAgreement {own : Option InputId} (p : ReorderState) (todo : ReorderVec)
    (key : U32) (index : Usize) (prev : U32)
    (calls : Unit → ReorderState → Core pureSignature ReorderOutput) (backing : ReorderBacking p.2.2.2.2.1) :
    PureReplyAgreement own ((reorderChoice p todo key index prev).evalWith calls
      (reorderChoice p todo key index prev).entry) := by
  unfold reorderChoice
  refine PrefixAgreement.mdite (fun _ => PrefixAgreement.mlift) ?_
  intro different
  refine PrefixAgreement.mbind (PrefixAgreement.membed
    (scope_backend.StorageView.view_node_flat_src.agreement backing.1 backing.2)) ?_
  intros
  exact PrefixAgreement.mlift

private def ReorderRetains (sv : ReorderView) : ReorderChoice → Prop
  | .inl _ => True
  | .inr saved => saved.2.2.2.1 = sv

-- The branch that repacks the recursive state keeps its input storage view.
private theorem reorderChoiceRetains {p : ReorderState} {todo : ReorderVec} {key : U32}
    {index : Usize} {prev : U32} {calls : Unit → ReorderState → Core pureSignature ReorderOutput}
    {q rest : Cursor pureSignature} {next : ReorderChoice}
    (run : (reorderChoice p todo key index prev).evalWith calls
      (reorderChoice p todo key index prev).entry q = ok (next, rest)) :
    ReorderRetains p.2.2.2.2.1 next := by
  unfold reorderChoice at run
  by_cases same : prev = p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [dite_eq_left same] at run
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    trivial
  · rw [dite_eq_right same] at run
    obtain ⟨_, _, _, tail⟩ := MBody.evalWith_bind_ok run
    have result := (MBody.evalWith_lift_ok tail).1
    obtain ⟨_, _, result⟩ := bind_eq_ok result
    obtain ⟨_, _, result⟩ := bind_eq_ok result
    obtain ⟨choice, _, result⟩ := bind_eq_ok result
    cases choice <;> cases Result.ok_injective result <;> trivial

theorem parse.reorder_jobs_loop1_loop0_src.agreement {todo : alloc.vec.Vec U32} {t : term.Terms} {n : Usize}
    {name_to_job : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {sv : scope_backend.StorageView} {owner : node_memo.NodeMemo U32}
    {dep_stamp in_deg out_deg : alloc.vec.Vec U32} {edges : alloc.vec.Vec (U32 × U32)}
    {i : Usize} {j : parse.Job} {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter parse.Job)}
    {i1 : Usize} {iu i2 i3 : U32} {s : scope_backend.Storage} {own : Option InputId}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record sv.storage.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record sv.storage.extra.base) :
    PureReplyAgreement own ((Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0
      todo t n name_to_job sv owner dep_stamp in_deg out_deg edges i j iter i1 iu i2 i3 s).eval (Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0
      todo t n name_to_job sv owner dep_stamp in_deg out_deg edges i j iter i1 iu i2 i3 s).entry) := by
  rw [Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0.eq_body]
  refine PrefixAgreement.mutual (fun _ p => ReorderBacking p.2.2.2.2.1) ?_ ⟨packed, extra⟩
  intro i p
  cases i
  intro calls oracle
  refine MemberAgreement.introCore fun backing => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
  intro popped q mid popRun legal
  cases found : popped.1 with
  | none => exact PrefixAgreement.mlift
  | some key =>
    refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
    intro index q mid castRun legal
    refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
    intro owner q mid lookupRun legal
    refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
    intro prev q mid subRun legal
    refine PrefixAgreement.mbind (reorderChoiceAgreement p popped.2 key index prev calls backing) ?_
    intro choice q mid readRun legal
    have retained := reorderChoiceRetains (p := p) (todo := popped.2) (key := key)
      (index := index) (prev := prev) readRun
    cases choice with
    | inl unchanged => exact PrefixAgreement.mcall (oracle _ _) backing
    | inr next =>
      refine PrefixAgreement.mcall (oracle _ _) ?_
      change ReorderBacking next.2.2.2.1
      change next.2.2.2.1 = p.2.2.2.2.1 at retained
      exact retained.symm ▸ backing

register_transfer_agreement parse.reorder_jobs_loop1_loop0_src.agreement for
  Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0

theorem parse.reorder_jobs_loop1_loop0_src {todo : alloc.vec.Vec U32} {t : term.Terms} {n : Usize}
    {name_to_job : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {sv : scope_backend.StorageView} {owner : node_memo.NodeMemo U32}
    {dep_stamp in_deg out_deg : alloc.vec.Vec U32} {edges : alloc.vec.Vec (U32 × U32)}
    {i : Usize} {j : parse.Job} {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter parse.Job)}
    {i1 : Usize} {iu i2 i3 : U32} {s : scope_backend.Storage} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : scope_backend.StorageView × node_memo.NodeMemo U32 × alloc.vec.Vec U32 ×
      alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record sv.storage.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record sv.storage.extra.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0
      todo t n name_to_job sv owner dep_stamp in_deg out_deg edges i j iter i1 iu i2 i3 s).eval (Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0
      todo t n name_to_job sv owner dep_stamp in_deg out_deg edges i j iter i1 iu i2 i3 s).entry q = ok (r, rest)) :
    Kernel.parse.reorder_jobs_loop1_loop0 todo t n name_to_job sv owner dep_stamp in_deg out_deg edges i j iter i1 iu i2 i3 s = ok r :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.reorder_jobs_loop1_loop0.recovers
    todo t n name_to_job sv owner dep_stamp in_deg out_deg edges i j iter i1 iu i2 i3 s) (parse.reorder_jobs_loop1_loop0_src.agreement packed extra) run legal

end Leap.Host.Transfer

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Fixpoint
open Leap.Host.Generated (PageRecordKind)

open Lean Meta Elab Term in
private meta def fastParamLoop : MetaM Expr := do
  forallTelescope (← inferType (Lean.mkConst
    ``Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0.eq_body)) fun _ type => do
    let some (_, _, body) := type.eq? | throwError "expected fast parameter loop equation"
    unless body.isAppOf ``Body.mutual do throwError "expected fast parameter mutual body"
    return body

open Lean Meta Elab Term in
local elab "fast_param_loop_type " part:ident : term => do
  let body ← fastParamLoop
  let args := body.getAppArgs
  let unit := Lean.mkConst ``Unit.unit
  match part.getId with
  | `state => return (mkApp args[2]! unit).headBeta
  | `output => return (mkApp args[3]! unit).headBeta
  | `screen | `dispatch =>
    let step := (mkApp2 args[4]! unit args[6]!).headBeta
    let afterIndex := step.appArg!.bindingBody!
    let afterPrevious := afterIndex.appArg!.bindingBody!
    if part.getId == `screen then
      return afterPrevious.appArg!.bindingDomain!
    else
      return afterPrevious.appArg!.bindingBody!.appArg!.bindingDomain!
  | _ => throwErrorAt part "expected a fast parameter loop type"

private abbrev FastParamState := fast_param_loop_type state
private abbrev FastParamScreen := fast_param_loop_type screen
private abbrev FastParamDispatch := fast_param_loop_type dispatch
private abbrev FastParamOutput := fast_param_loop_type output

open Lean Meta Elab Term in
local elab "fast_param_view " stateTerm:term:max : term => do
  let mut state ← elabTermEnsuringType stateTerm (mkConst ``FastParamState)
  for _ in [:41] do
    state := mkProj ``Prod 1 state
  return mkProj ``Prod 0 state

private abbrev fastParamView (state : FastParamState) : scope_backend.StorageView :=
  fast_param_view state

private def FastParamBacking (state : FastParamState) : Prop :=
  FlatBaseOK PageRecordKind.Univ.record state.1.u.levels.base ∧
  FlatBaseOK PageRecordKind.PackedNode.record (fastParamView state).storage.packed.base ∧
  FlatBaseOK PageRecordKind.ArrayU322.record (fastParamView state).storage.extra.base ∧
  FlatBaseOK PageRecordKind.U32.record (fastParamView state).storage.level_args.base

private abbrev FastParamMember :=
  MBody pureSignature Unit (fun _ => FastParamState) (fun _ => FastParamOutput)

open Lean Meta Elab Term in
local elab "fast_param_dispatch " stateTerm:term:max indexTerm:term:max screenTerm:term:max : term => do
  let state ← elabTermEnsuringType stateTerm (mkConst ``FastParamState)
  let index ← elabTermEnsuringType indexTerm (mkConst ``Usize)
  let screen ← elabTermEnsuringType screenTerm (mkConst ``FastParamScreen)
  let mut args := #[]
  let mut tail := state
  for _ in [:49] do
    args := args.push (mkProj ``Prod 0 tail)
    tail := mkProj ``Prod 1 tail
  let eqTerm := mkAppN
    (mkConst ``Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0.eq_body) (args.push tail)
  let some (_, _, body) := (← inferType eqTerm).eq? | throwError "expected fast parameter loop equation"
  unless body.isAppOf ``Body.mutual do throwError "expected fast parameter mutual body"
  let member := (mkApp2 body.getAppArgs[4]! (mkConst ``Unit.unit) state).headBeta
  let screened := (mkApp member.appArg! index).headBeta
  let zero ← elabTermEnsuringType (← `(0#u16)) (mkConst ``U16)
  let mask := (mkApp screened.appArg! zero).headBeta
  let dispatch := (mkApp mask.appArg! screen).headBeta
  unless dispatch.isAppOf ``MBody.bind do throwError "expected fast parameter dispatch bind"
  return dispatch.appFn!.appArg!

private noncomputable def fastParamDispatch (state : FastParamState) (index : Usize)
    (screen : FastParamScreen) : FastParamMember FastParamDispatch :=
  fast_param_dispatch state index screen

private theorem fastParamDispatchAgreement {own : Option InputId} (state : FastParamState) (index : Usize)
    (screen : FastParamScreen) (calls : Unit → FastParamState → Core pureSignature FastParamOutput)
    (backing : FastParamBacking state) :
    PureReplyAgreement own ((fastParamDispatch state index screen).evalWith calls
      (fastParamDispatch state index screen).entry) := by
  rcases backing with ⟨levels, packed, extra, args⟩
  unfold fastParamDispatch
  transfer_agreement

-- Recursive states are constructed by the final lift from the input terms and view.
private theorem fastParamDispatchRetains {state : FastParamState} {index : Usize} {screen : FastParamScreen}
    {calls : Unit → FastParamState → Core pureSignature FastParamOutput} {q rest : Cursor pureSignature}
    {next : FastParamState}
    (run : (fastParamDispatch state index screen).evalWith calls
      (fastParamDispatch state index screen).entry q = ok (.inr (.inl next), rest)) :
    next.1 = state.1 ∧ fastParamView next = fastParamView state := by
  cases screen with
  | inr stopped =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  | inl previous =>
    iterate 5 obtain ⟨_, _, _, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨choice, _, _, tail⟩ := MBody.evalWith_bind_ok run
    have result := (MBody.evalWith_lift_ok tail).1
    obtain ⟨stateResult, assembled, finished⟩ := bind_eq_ok result
    cases choice with
    | inl children =>
      cases Result.ok_injective assembled
      cases Result.ok_injective finished
      exact ⟨rfl, rfl⟩
    | inr done =>
      cases done <;> cases Result.ok_injective assembled <;> cases Result.ok_injective finished

theorem parse.Input.params_within_fast_loop0_loop0_loop0_src.agreement
    {t : term.Terms}
    {e : env.Environment} {im im1 im2 : parse.IndexMap} {i : Usize}
    {nz : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {c : parse.checkers.Checkers} {v : alloc.vec.Vec parse.Job} {flat1 b : Bool}
    {v1 : alloc.vec.Vec U64} {b1 : Bool} {v2 : alloc.vec.Vec nbe.Store}
    {p p1 :
      nbe.Known ×
        std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher
          alloc.alloc.Global}
    {a : alloc.sync.Arc synthetic.Context} {i1 : U64} {nm : node_memo.NodeMemo Bool}
    {v3 : alloc.vec.Vec U32}
    {hm :
      std.collections.hash.map.HashMap U32 U8 rustc_hash.FxBuildHasher
        alloc.alloc.Global}
    {nm1 : node_memo.NodeMemo (Option U128)} {v4 : alloc.vec.Vec U128}
    {hm1 :
      std.collections.hash.map.HashMap U128 U16 rustc_hash.FxBuildHasher
        alloc.alloc.Global}
    {nm2 : node_memo.NodeMemo U16} {v5 : alloc.vec.Vec U32}
    {o : Option U64} {v6 : alloc.vec.Vec Usize} {b2 b3 : Bool}
    {o1 : Option parse.Clique} {mv : parse.views.ModuleViews}
    {f : declaration.identical.Fingerprints} {b4 : Bool} {o2 : Option U32} {enabled : Bool} {root : U32}
    {decl_mask : U128} {mask_id : U16} {flat2 : Bool} {nodes_len : Usize}
    {sv : scope_backend.StorageView} {last_prev last_inter_id : U16} {decl_mask1 : U128}
    {last_leaf_id : U16} {param_ok : alloc.vec.Vec U16} {e1 e2 : U32}
    {s : scope_backend.Storage} {own : Option InputId}
    (levels : FlatBaseOK PageRecordKind.Univ.record t.u.levels.base)
    (packed : FlatBaseOK PageRecordKind.PackedNode.record sv.storage.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record sv.storage.extra.base)
    (args : FlatBaseOK PageRecordKind.U32.record sv.storage.level_args.base) :
    PureReplyAgreement own ((Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0
      t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root
        decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0
      t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root
        decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s).entry) := by
  rw [Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0.eq_body]
  refine PrefixAgreement.mutual (fun _ => FastParamBacking) ?_ ⟨levels, packed, extra, args⟩
  intro i state
  cases i
  intro calls oracle
  refine MemberAgreement.introCore fun backing => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
  intro index q mid indexRun legal
  refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
  intro previous q mid previousRun legal
  refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
  intro screen q mid screenRun legal
  refine PrefixAgreement.mbind (fastParamDispatchAgreement state index screen calls backing) ?_
  intro result q mid dispatchRun legal
  cases result with
  | inl done => exact PrefixAgreement.mlift
  | inr continuation =>
    cases continuation with
    | inr done => exact PrefixAgreement.mlift
    | inl next =>
      obtain ⟨sameTerms, sameView⟩ := fastParamDispatchRetains (state := state) (index := index)
        (screen := screen) dispatchRun
      rcases backing with ⟨levels, packed, extra, args⟩
      exact PrefixAgreement.mcall (oracle _ _)
        ⟨sameTerms.symm ▸ levels, sameView.symm ▸ packed, sameView.symm ▸ extra, sameView.symm ▸ args⟩

register_transfer_agreement parse.Input.params_within_fast_loop0_loop0_loop0_src.agreement for
  Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0

theorem parse.Input.params_within_fast_loop0_loop0_loop0_src
    {t : term.Terms}
    {e : env.Environment} {im im1 im2 : parse.IndexMap} {i : Usize}
    {nz : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {c : parse.checkers.Checkers} {v : alloc.vec.Vec parse.Job} {flat1 b : Bool}
    {v1 : alloc.vec.Vec U64} {b1 : Bool} {v2 : alloc.vec.Vec nbe.Store}
    {p p1 :
      nbe.Known ×
        std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher
          alloc.alloc.Global}
    {a : alloc.sync.Arc synthetic.Context} {i1 : U64} {nm : node_memo.NodeMemo Bool}
    {v3 : alloc.vec.Vec U32}
    {hm :
      std.collections.hash.map.HashMap U32 U8 rustc_hash.FxBuildHasher
        alloc.alloc.Global}
    {nm1 : node_memo.NodeMemo (Option U128)} {v4 : alloc.vec.Vec U128}
    {hm1 :
      std.collections.hash.map.HashMap U128 U16 rustc_hash.FxBuildHasher
        alloc.alloc.Global}
    {nm2 : node_memo.NodeMemo U16} {v5 : alloc.vec.Vec U32}
    {o : Option U64} {v6 : alloc.vec.Vec Usize} {b2 b3 : Bool}
    {o1 : Option parse.Clique} {mv : parse.views.ModuleViews}
    {f : declaration.identical.Fingerprints} {b4 : Bool} {o2 : Option U32} {enabled : Bool} {root : U32}
    {decl_mask : U128} {mask_id : U16} {flat2 : Bool} {nodes_len : Usize}
    {sv : scope_backend.StorageView} {last_prev last_inter_id : U16} {decl_mask1 : U128}
    {last_leaf_id : U16} {param_ok : alloc.vec.Vec U16} {e1 e2 : U32}
    {s : scope_backend.Storage}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : fast_param_loop_type output}
    (levels : FlatBaseOK PageRecordKind.Univ.record t.u.levels.base)
    (packed : FlatBaseOK PageRecordKind.PackedNode.record sv.storage.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record sv.storage.extra.base)
    (args : FlatBaseOK PageRecordKind.U32.record sv.storage.level_args.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0
      t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root
        decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s).eval
      (Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0
      t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root
        decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s).entry q = ok (r, rest)) :
    Kernel.parse.Input.params_within_fast_loop0_loop0_loop0 t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root
        decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s = ok r :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.Input.params_within_fast_loop0_loop0_loop0.recovers
    t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root
        decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s)
    (parse.Input.params_within_fast_loop0_loop0_loop0_src.agreement levels packed extra args) run legal

end Leap.Host.Transfer

-- The iterator transport preserves both stores for nested-key comparison.
derive_transfer_source Leap.Host.Transfer.StdModel.find.i205454776_src
  from Leap.Host.Twin.Body.StdModel.find.i205454776.LeapRefinement.Host.Twin.Bodies.L022_0
  with "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.0.4.0" "1.0.0.5.0" "1.0.1.0.0"

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Fixpoint
open Leap.Host.Generated (PageRecordKind)

private abbrev ParamsSeen :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev ParamsTodo := alloc.vec.Vec U32

private abbrev ParamsState := Slice U32 × ParamsTodo × term.Terms × ParamsSeen

private abbrev ParamsMember :=
  MBody pureSignature Unit (fun _ => ParamsState) (fun _ => Bool)

private abbrev ParamsNext := (term.Terms × ParamsTodo × ParamsSeen) ⊕ Bool

private abbrev ParamsChoice := (ParamsTodo × ParamsSeen × U32 × U32) ⊕ ParamsNext

private def ParamsBacking (p : ParamsState) : Prop :=
  FlatBaseOK PageRecordKind.PackedNode.record p.2.2.1.scope.packed.base ∧
  FlatBaseOK PageRecordKind.ArrayU322.record p.2.2.1.scope.extra.base ∧
  FlatBaseOK PageRecordKind.U32.record p.2.2.1.scope.level_args.base ∧
  FlatBaseOK PageRecordKind.Univ.record p.2.2.1.u.levels.base

open Lean Meta Elab Term in
local elab "params_within_fragment " segment:ident stateTerm:term:max todoTerm:term:max
    seenTerm:term:max keyTerm:term:max nodeTerm:term:max : term => do
  let p ← elabTermEnsuringType stateTerm (mkConst ``ParamsState)
  let todo ← elabTermEnsuringType todoTerm (mkConst ``ParamsTodo)
  let seen ← elabTermEnsuringType seenTerm (mkConst ``ParamsSeen)
  let key ← elabTermEnsuringType keyTerm (mkConst ``U32)
  let node ← elabTermEnsuringType nodeTerm (mkConst ``scope_backend.NodeView)
  let ps := mkProj ``Prod 0 p
  let rest := mkProj ``Prod 1 p
  let info := mkProj ``Prod 1 rest
  let terms := mkProj ``Prod 0 info
  let storage := mkProj ``term.Terms 0 terms
  let eqTerm := mkAppN (mkConst ``Twin.Body.Kernel.inductive.params_within_loop.eq_body)
    #[ps, todo, terms, seen]
  let some (_, _, body) := (← inferType eqTerm).eq? | throwError "expected params loop equation"
  unless body.isAppOf ``Body.mutual do throwError "expected params loop"
  let member := (mkApp2 body.getAppArgs[4]! (mkConst ``Unit.unit) p).headBeta
  let someKey ← mkAppM ``Option.some #[key]
  let popped ← mkAppM ``Prod.mk #[someKey, todo]
  let dispatch := (mkApp member.appArg! popped).headBeta
  unless dispatch.isAppOf ``Option.casesOn do throwError "expected worklist dispatch"
  let read := (mkApp dispatch.appArg! key).headBeta
  let check := (mkApp read.appArg! storage).headBeta
  let trueValue := Lean.mkConst ``Bool.true
  let isPoly := (mkApp check.appArg! trueValue).headBeta
  unless isPoly.isAppOf ``dite do throwError "expected polymorphism test"
  let yes ← mkEqRefl trueValue
  let insert := (mkApp isPoly.appFn!.appArg! yes).headBeta
  let inserted ← mkAppM ``Prod.mk #[trueValue, seen]
  let isNew := (mkApp insert.appArg! inserted).headBeta
  unless isNew.isAppOf ``dite do throwError "expected seen test"
  let read := (mkApp isNew.appFn!.appArg! yes).headBeta
  let view := (mkApp read.appArg! storage).headBeta
  let tail := (mkApp view.appArg! node).headBeta
  unless tail.isAppOf ``MBody.bind do throwError "expected node dispatch bind"
  match segment.getId with
  | `dispatch => return tail.appFn!.appArg!
  | `tail => return tail
  | _ => throwErrorAt segment "expected params loop fragment"

private noncomputable def paramsChoice (p : ParamsState) (todo : ParamsTodo) (seen : ParamsSeen)
    (key : U32) (node : scope_backend.NodeView) : ParamsMember ParamsChoice :=
  params_within_fragment dispatch p todo seen key node

private noncomputable def paramsTail (p : ParamsState) (todo : ParamsTodo) (seen : ParamsSeen)
    (key : U32) (node : scope_backend.NodeView) : ParamsMember Bool :=
  params_within_fragment tail p todo seen key node

private theorem paramsChoiceAgreement {own : Option InputId} (p : ParamsState) (todo : ParamsTodo)
    (seen : ParamsSeen) (key : U32) (node : scope_backend.NodeView)
    (calls : Unit → ParamsState → Core pureSignature Bool) (backing : ParamsBacking p) :
    PureReplyAgreement own ((paramsChoice p todo seen key node).evalWith calls
      (paramsChoice p todo seen key node).entry) := by
  rcases backing with ⟨packed, extra, args, levels⟩
  cases node
  case «Sort» =>
    unfold paramsChoice
    refine PrefixAgreement.mbind (PrefixAgreement.membed (term.Universes.level_allowed_flat_src.agreement levels)) ?_
    intros
    exact PrefixAgreement.mlift
  case Const =>
    unfold paramsChoice
    refine PrefixAgreement.mdite (fun _ => PrefixAgreement.mlift) ?_
    intro
    refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
    intro value q mid run legal
    have result := (MBody.evalWith_lift_ok run).1
    change ok p.2.2.1.scope = ok value at result
    cases Result.ok_injective result
    refine PrefixAgreement.mbind (PrefixAgreement.membed
      (scope_backend.Storage.with_const_universe_args.i1914011973_src.agreement packed args levels)) ?_
    intros
    exact PrefixAgreement.mlift
  all_goals exact PrefixAgreement.mlift

private def ParamsRetains (t : term.Terms) : ParamsNext → Prop
  | .inl state => state.1 = t
  | .inr _ => True

-- Only continuations that return a worklist need to carry the input term store.
private theorem paramsChoiceRetains {p : ParamsState} {todo : ParamsTodo} {seen : ParamsSeen}
    {key : U32} {node : scope_backend.NodeView} {calls : Unit → ParamsState → Core pureSignature Bool}
    {q rest : Cursor pureSignature} {next : ParamsNext}
    (run : (paramsChoice p todo seen key node).evalWith calls (paramsChoice p todo seen key node).entry q =
      ok (.inr next, rest)) : ParamsRetains p.2.2.1 next := by
  cases node
  case «Sort» =>
    obtain ⟨_, _, _, tail⟩ := MBody.evalWith_bind_ok run
    have result := (MBody.evalWith_lift_ok tail).1
    split at result <;> cases Result.ok_injective result <;> trivial
  case Const nameKey empty =>
    cases empty with
    | true =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      rfl
    | false =>
      obtain ⟨_, _, _, tail⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, _, _, tail⟩ := MBody.evalWith_bind_ok tail
      have result := (MBody.evalWith_lift_ok tail).1
      split at result <;> cases Result.ok_injective result <;> trivial
  case Let =>
    have result := (MBody.evalWith_lift_ok run).1
    obtain ⟨_, _, result⟩ := bind_eq_ok result
    obtain ⟨_, _, result⟩ := bind_eq_ok result
    obtain ⟨_, _, result⟩ := bind_eq_ok result
    cases Result.ok_injective result
    rfl
  case Proj =>
    have result := (MBody.evalWith_lift_ok run).1
    obtain ⟨_, _, result⟩ := bind_eq_ok result
    cases Result.ok_injective result
    rfl
  all_goals cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  all_goals rfl

private def paramsNext (t : term.Terms) (choice : ParamsChoice) : Result ParamsNext :=
  Sum.casesOn choice (fun t1 => do
    let (todo, seen, a, b) := t1
    let todo ← todo.push a
    let todo ← todo.push b
    ok (.inl (t, todo, seen))) (fun next => ok next)

private theorem paramsNextRetains {t : term.Terms} {choice : ParamsChoice} {next : ParamsNext}
    (retained : ∀ s, choice = .inr s → ParamsRetains t s) (run : paramsNext t choice = ok next) :
    ParamsRetains t next := by
  cases choice with
  | inl state =>
    rcases state with ⟨todo, seen, a, b⟩
    obtain ⟨_, _, tail⟩ := bind_eq_ok run
    obtain ⟨_, _, tail⟩ := bind_eq_ok tail
    cases Result.ok_injective tail
    rfl
  | inr state =>
    exact Result.ok_injective run ▸ retained state rfl

private theorem paramsChoiceThen {own : Option InputId} (p : ParamsState) (todo : ParamsTodo)
    (seen : ParamsSeen) (key : U32) (node : scope_backend.NodeView)
    (calls : Unit → ParamsState → Core pureSignature Bool)
    (oracle : ∀ i state, CoreSpec (MemberAgreement (Out := fun _ => Bool) own (fun _ => ParamsBacking) i state)
      (calls i state))
    (backing : ParamsBacking p) :
    PureReplyAgreement own ((paramsTail p todo seen key node).evalWith calls
      (paramsTail p todo seen key node).entry) := by
  unfold paramsTail
  refine PrefixAgreement.mbind (paramsChoiceAgreement p todo seen key node calls backing) ?_
  intro choice q mid firstRun legal
  refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
  intro next mid1 rest nextRun legalMid
  have retained : ParamsRetains p.2.2.1 next := by
    refine paramsNextRetains (choice := choice) ?_ ?_
    · intro result observed
      exact paramsChoiceRetains (p := p) (todo := todo) (seen := seen) (key := key)
        (node := node) (observed ▸ firstRun)
    · have returned := (MBody.evalWith_lift_ok nextRun).1
      cases choice <;> exact returned
  cases next with
  | inl state =>
    refine PrefixAgreement.mcall (oracle _ _) ?_
    change state.1 = p.2.2.1 at retained
    exact retained.symm ▸ backing
  | inr val => exact PrefixAgreement.mlift

theorem inductive.params_within_loop_src.agreement {ps : Slice U32} {todo : alloc.vec.Vec U32}
    {t : term.Terms}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {own : Option InputId}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base)
    (args : FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base)
    (levels : FlatBaseOK PageRecordKind.Univ.record t.u.levels.base) :
    PureReplyAgreement own ((Twin.Body.Kernel.inductive.params_within_loop ps todo t seen).eval
      (Twin.Body.Kernel.inductive.params_within_loop ps todo t seen).entry) := by
  rw [Twin.Body.Kernel.inductive.params_within_loop.eq_body]
  refine PrefixAgreement.mutual (fun _ => ParamsBacking) ?_ ⟨packed, extra, args, levels⟩
  intro i p
  cases i
  intro calls oracle
  refine MemberAgreement.introCore fun backing => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
  intro popped q mid popRun legal
  cases found : popped.1 with
  | none => exact PrefixAgreement.mlift
  | some key =>
    refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
    intro storage q mid derefRun legal
    have result := (MBody.evalWith_lift_ok derefRun).1
    change ok p.2.2.1.scope = ok storage at result
    cases Result.ok_injective result
    refine PrefixAgreement.mbind (PrefixAgreement.membed
      (scope_backend.Storage.polymorphic_at_flat_src.agreement backing.1)) ?_
    intro polymorphic q mid flagRun legal
    refine PrefixAgreement.mdite ?_ (fun _ => PrefixAgreement.mcall (oracle _ _) backing)
    intro isPoly
    refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
    intro inserted q mid insertRun legal
    refine PrefixAgreement.mdite ?_ (fun _ => PrefixAgreement.mcall (oracle _ _) backing)
    intro newKey
    refine PrefixAgreement.mbind PrefixAgreement.mlift ?_
    intro storage q mid derefRun legal
    have result := (MBody.evalWith_lift_ok derefRun).1
    change ok p.2.2.1.scope = ok storage at result
    cases Result.ok_injective result
    refine PrefixAgreement.mbind (PrefixAgreement.membed
      (scope_backend.Storage.view_node_flat_src.agreement backing.1 backing.2.1)) ?_
    intro node q mid viewRun legal
    exact paramsChoiceThen p popped.2 inserted.2 key node calls oracle backing

register_transfer_agreement inductive.params_within_loop_src.agreement for
  Twin.Body.Kernel.inductive.params_within_loop

theorem inductive.params_within_loop_src {ps : Slice U32} {todo : alloc.vec.Vec U32}
    {t : term.Terms}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base)
    (args : FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base)
    (levels : FlatBaseOK PageRecordKind.Univ.record t.u.levels.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.params_within_loop ps todo t seen).eval
      (Twin.Body.Kernel.inductive.params_within_loop ps todo t seen).entry q = ok (r, rest)) :
    Kernel.inductive.params_within_loop ps todo t seen = ok r :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.inductive.params_within_loop.recovers ps todo t seen)
    (inductive.params_within_loop_src.agreement packed extra args levels) run legal

end Leap.Host.Transfer

-- The initial worklist specializes the loop agreement to this parameter slice.
derive_transfer_source Leap.Host.Transfer.inductive.params_within_src
  from Leap.Host.Twin.Body.Kernel.inductive.params_within
  with "0.0.0.0" "0.0.1.0" "0.0.2.0" "0.1.0.0"

-- The predicate checks the rule body with its captured parameter slice.
derive_transfer_source Leap.Host.Transfer.inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut_src
  from Leap.Host.Twin.Body.Kernel.inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut
  with "0.0.0.0.0" "0.0.0.1.0" "0.0.0.2.0" "0.0.1.0.0"

-- The iterator repeats the captured rule predicate for each entry.
derive_transfer_source Leap.Host.Transfer.StdModel.any.i2557791095_src
  from Leap.Host.Twin.Body.StdModel.any.i2557791095.LeapRefinement.Host.Twin.Bodies.L015_0
  with "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.1.0.0"

-- The generation-error loops use the guarded flat backing of the input's declaration map.
derive_transfer_source Leap.Host.Transfer.ReadOnlyLoopReplay.inductive.generation_error_loop1_src
  from Leap.Host.Twin.Body.Kernel.inductive.generation_error_loop1
  with "1.1.0"

derive_transfer_source Leap.Host.Transfer.ReadOnlyLoopReplay.inductive.generation_error_loop2_src
  from Leap.Host.Twin.Body.Kernel.inductive.generation_error_loop2
  with "1.1.0"

derive_transfer_source Leap.Host.Transfer.ReadOnlyLoopReplay.inductive.generation_error_loop3_src
  from Leap.Host.Twin.Body.Kernel.inductive.generation_error_loop3
  with "1.1.0"
