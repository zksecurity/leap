import Kernel.Funs
import Layered.Check.Unwind

/-!
# State preserved by the universe-scope check

The fast parameter check updates its memo tables and worklists. Restoring
those fields recovers its input state.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

def restoreUniverseScopeCaches (saved current : parse.Input) : parse.Input :=
  { current with
    level_param_ids := saved.level_param_ids
    level_masks := saved.level_masks
    expr_param_ok := saved.expr_param_ok
    param_mask_table := saved.param_mask_table
    param_mask_ids := saved.param_mask_ids
    param_todo := saved.param_todo
    stream_memo := saved.stream_memo }

private theorem universeScopeFrame_trans {a b c : parse.Input}
    (h₁ : restoreUniverseScopeCaches b a = b) (h₂ : restoreUniverseScopeCaches c b = c) :
    restoreUniverseScopeCaches c a = c := by
  change restoreUniverseScopeCaches c (restoreUniverseScopeCaches b a) = c
  rw [h₁, h₂]

private theorem restore_frame (saved : parse.Input) {a b : parse.Input}
    (h : restoreUniverseScopeCaches b a = b) :
    restoreUniverseScopeCaches saved a = restoreUniverseScopeCaches saved b := by
  change restoreUniverseScopeCaches saved (restoreUniverseScopeCaches b a) = _
  rw [h]

open Lean Elab Tactic Meta in
/-- Express every frame equality using the original input's saved caches. -/
elab "restore_frames " saved:ident : tactic => withMainContext do
  let original := (← getLocalDeclFromUserName saved.getId).toExpr
  let mut frames := #[]
  for decl in (← getLCtx) do
    let type ← whnfR decl.type
    let some (_, lhs, _) := type.eq? | continue
    unless lhs.consumeMData.getAppFn.isConstOf ``restoreUniverseScopeCaches do continue
    frames := frames.push decl.toExpr
  for evidence in frames.reverse do
    if (← getGoals).isEmpty then break
    let frame ← mkAppM ``restore_frame #[original, evidence]
    let goal ← getMainGoal
    let localName ← mkFreshUserName (Name.mkSimple "hFrame")
    let goal ← goal.assert localName (← inferType frame) frame
    let (_, goal) ← goal.intro1P
    replaceMainGoal [goal]
    let localIdent := mkIdent localName
    evalTactic (← `(tactic| try rw [$localIdent:ident]))

private theorem level_param_bit_frame {self self' : parse.Input} {nm : U32} {o : Option U128}
    (h : parse.Input.level_param_bit self nm = Result.ok (o, self')) :
    restoreUniverseScopeCaches self self' = self := by
  unfold parse.Input.level_param_bit at h
  obtain ⟨⟨bit, caches⟩, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

open Lean Elab Tactic Meta in
/-- Split the inaccessible locals of product type that `h` mentions (Aeneas names closure
states by `def`, so `cases_type` does not see them). -/
private partial def destructTuplesCore (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let some h := (← getLCtx).findFromUserName? `h | return [g]
  let hType ← instantiateMVars h.type
  for d in ← getLCtx do
    if d.isImplementationDetail || !d.userName.hasMacroScopes || !hType.containsFVar d.fvarId then continue
    if (← whnfD d.type).isAppOf ``Prod then
      let mut out := []
      for sg in ← g.cases d.fvarId do
        out := out ++ (← destructTuplesCore sg.mvarId)
      return out
  return [g]

open Lean Elab Tactic Meta in
elab "destruct_tuples" : tactic => do
  let mut out := []
  for g in ← getGoals do
    out := out ++ (← destructTuplesCore g)
  setGoals out

private theorem restore_terms {a b : parse.Input} (h : restoreUniverseScopeCaches b a = b) :
    a.t = b.t :=
  (congrArg parse.Input.t h : (restoreUniverseScopeCaches b a).t = b.t)

open Lean Elab Tactic Meta in
/-- Close a goal from an equation `ok x = Result.ok out` in the context. -/
elab "close_ok" : tactic => withMainContext do
  for d in ← getLCtx do
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    unless l.isAppOfArity ``Aeneas.Std.Result.ok 2 && r.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    let saved ← saveState
    try
      let pf ← mkAppM ``Aeneas.Std.Result.ok_injective #[d.toExpr]
      let (_, g) ← (← (← getMainGoal).assert `hOk (← inferType pf) pf).intro1P
      replaceMainGoal [g]
      evalTactic (← `(tactic| (subst $(mkIdent `hOk):ident; rfl)))
      return
    catch _ => saved.restore
  throwError "close_ok: no closing Result.ok equation"

open Lean Elab Tactic Meta in
/-- Rewrite the goal with the terms of every restored-cache equation and close it. -/
elab "close_restore" : tactic => withMainContext do
  for d in ← getLCtx do
    let some (_, l, _) := (← instantiateMVars d.type).eq? | continue
    unless l.getAppFn.isConstOf ``restoreUniverseScopeCaches do continue
    let saved ← saveState
    try
      let g ← getMainGoal
      let r ← g.rewrite (← g.getType) (← mkAppM ``restore_terms #[d.toExpr])
      replaceMainGoal [← g.replaceTargetEq r.eNew r.eqProof]
      evalTactic (← `(tactic| first | rfl | (cases self; subst_vars; rfl)))
      return
    catch _ => saved.restore
  throwError "close_restore: no closing frame"

open Lean Elab Tactic Meta in
private def scopeTuple? (e : Expr) : Option Expr := do
  let (pair, body) ← if e.isAppOfArity ``Aeneas.Std.uncurry 5 then
      some (e.getArg! 4, e.getArg! 3)
    else if e.isAppOfArity ``Prod.casesOn 5 || e.isAppOfArity ``Prod.recOn 5 then
      some (e.getArg! 3, e.getArg! 4)
    else if e.isAppOfArity ``Prod.rec 5 then
      some (e.getArg! 4, e.getArg! 3)
    else none
  let first := if pair.isAppOf ``Prod.mk then pair.getArg! 2 else .proj ``Prod 0 pair
  let second := if pair.isAppOf ``Prod.mk then pair.getArg! 3 else .proj ``Prod 1 pair
  return (mkApp2 body first second).headBeta

open Lean Elab Tactic Meta in
/-- Follow the terms and input through the scope scan, treating cache-only computations as opaque binds. -/
elab "scope_step " h:ident lems:ident* : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars decl.type
  let some (_, lhs, rhs) := ty.eq? | throwError "expected a scan equation"
  unless rhs.isAppOf ``Result.ok do throwError "expected an accepted scan"
  let lhs := lhs.consumeMData
  let isBind := lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind
  let m := if isBind then (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData else lhs
  if m.isLet || m.getAppFn.isLambda then
    let reduced := if m.isLet then m.letBody!.instantiate1 m.letValue! else m.headBeta
    unwindLead h m reduced
    return
  if let some reduced := scopeTuple? m then
    unwindLead h m reduced
    return
  let matcher ← matchMatcherApp? m
  let isIf := m.isAppOf ``ite || m.isAppOf ``dite
  let nestedBind := m.isAppOf ``Bind.bind || m.isAppOf ``Aeneas.Std.bind
  if isBind then
    let valType := lhs.getArg! (lhs.getAppNumArgs - 4)
    let containsFrame := (valType.find? fun ty => ty.isConstOf ``term.Terms || ty.isConstOf ``parse.Input).isSome
    unless m.isAppOf ``Result.ok || (containsFrame && (isIf || matcher.isSome || nestedBind)) do
      let value := mkIdent (← mkFreshUserName `value)
      let step := mkIdent (← mkFreshUserName `step)
      let accepted := mkIdent (← mkFreshUserName `accepted)
      let k := lhs.getArg! (lhs.getAppNumArgs - 1)
      let proof := mkAppN (mkConst ``bind_eq_ok)
        #[valType, lhs.getArg! (lhs.getAppNumArgs - 3), m, k, rhs.appArg!, decl.toExpr]
      let g ← getMainGoal
      let g ← g.assert accepted.getId (← inferType proof) proof
      let (_, g) ← g.intro1P
      replaceMainGoal [g]
      evalTactic (← `(tactic| clear $h:ident))
      evalTactic (← `(tactic| obtain ⟨$value, $step, $h:ident⟩ := $accepted:ident))
      withMainContext do
        let head := m.getAppFn.constName?
        for lem in lems do
          if head.isSome && (← unwindLemmaHead lem.getId) == head then
            evalTactic (← `(tactic| have := $lem $step))
        evalTactic (← `(tactic| clear $step:ident))
      return
  if isBind && nestedBind then
    let eqn := if lhs.isAppOf ``Bind.bind then ``bind_assoc_eq else ``Aeneas.Std.bind_assoc
    unwindReplace h fun evidence => do
      let first := m.getArg! (m.getAppNumArgs - 2)
      let thenFirst := m.getArg! (m.getAppNumArgs - 1)
      let thenSecond := lhs.getArg! (lhs.getAppNumArgs - 1)
      mkEqTrans (← mkEqSymm (← mkAppM eqn #[first, thenFirst, thenSecond])) evidence
    return
  if let some app := matcher then
    if let #[discr] := app.discrs then
      if discr.isFVar && (← inferType discr).isAppOf ``Sum then
        let branches ← (← getMainGoal).cases discr.fvarId!
        replaceMainGoal (branches.toList.map (·.mvarId))
        return
  if isIf then
    evalTactic (← `(tactic| unwind_cond $h:ident))
  else
    unwindStepCore h lems ty

open Lean Elab Tactic Meta in
elab "scope_return " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := decl.type.eq? | throwError "expected a scan equation"
  unless lhs.isAppOf ``Result.ok do throwError "expected a scan return"
  evalTactic (← `(tactic| cases Result.ok_injective $h:ident))

private theorem scan_terms_return {α β : Type} {value out : (term.Terms × α) ⊕ (term.Terms × β)}
    (h : Result.ok value = Result.ok out) :
    Sum.elim (fun x => x.1) (fun x => x.1) out =
      Sum.elim (fun x => x.1) (fun x => x.1) value :=
  congrArg (Sum.elim (fun x => x.1) (fun x => x.1)) (Result.ok_injective h).symm

open Lean Elab Tactic Meta in
elab "close_inner_scan " h:ident loop:ident ih:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected a scan equation"
  let goal ← getMainGoal
  let proof ← if lhs.isAppOf ``Result.ok then
      mkAppM ``scan_terms_return #[decl.toExpr]
    else
      let loop ← getLocalDeclFromUserName loop.getId
      unless lhs.getAppFn == loop.toExpr && rhs.isAppOf ``Result.ok do
        throwError "expected a recursive scan call"
      let ih ← getLocalDeclFromUserName ih.getId
      pure <| mkAppN ih.toExpr (lhs.getAppArgs ++ #[rhs.appArg!, decl.toExpr])
  goal.assign proof
  replaceMainGoal []

/-- The inner scan of a node's children threads the terms through unchanged. -/
private theorem params_scan_inner_terms :
    ∀ t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s out,
      parse.Input.params_within_fast_loop0_loop0_loop0 t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s = Aeneas.Std.Result.ok out →
        Sum.elim (fun x => x.1) (fun x => x.1) out = t := by
  partial_induct parse.Input.params_within_fast_loop0_loop0_loop0
  intro loop ih t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s out h
  repeat' (scope_step h)
  all_goals close_inner_scan h loop ih

private theorem params_scan_inner_terms' {t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s} {out}
    (h : parse.Input.params_within_fast_loop0_loop0_loop0 t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s = Aeneas.Std.Result.ok out) :
    Sum.elim (fun x => x.1) (fun x => x.1) out = t := by
  exact params_scan_inner_terms t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok e1 e2 s out h

open Lean Elab Tactic Meta in
/-- Record that the inner scan bound in a hypothesis returned the terms it was given. -/
elab "inner_scan_terms" : tactic => withMainContext do
  for d in ← getLCtx do
    let some (_, l, _) := (← instantiateMVars d.type).eq? | continue
    unless l.getAppFn.isConstOf ``parse.Input.params_within_fast_loop0_loop0_loop0 do continue
    let pf ← mkAppM ``params_scan_inner_terms' #[d.toExpr]
    let (_, g) ← (← (← getMainGoal).assert `hInner (← inferType pf) pf).intro1P
    replaceMainGoal [g]
    let hInner := mkIdent `hInner
    evalTactic (← `(tactic| simp only [Sum.elim_inl, Sum.elim_inr] at $hInner:ident))
    withMainContext do
      let eqs := (← getLCtx).foldl (init := #[]) fun acc d =>
        match d.type.eq? with
        | some (_, _, rhs) => if rhs.isAppOf ``Prod.mk then acc.push d.toExpr else acc
        | none => acc
      for eqExpr in eqs do
        withMainContext do
          try
            let hInnerDecl ← getLocalDeclFromUserName `hInner
            let r ← (← getMainGoal).rewrite hInnerDecl.type eqExpr
            let g' ← (← getMainGoal).replaceLocalDecl hInnerDecl.fvarId r.eNew r.eqProof
            replaceMainGoal [g'.mvarId]
          catch _ => pure ()
    evalTactic (← `(tactic| try dsimp only at $hInner:ident))
    evalTactic (← `(tactic| subst $hInner:ident))
    return

/-- The worklist scan threads the terms through unchanged. -/
private theorem params_scan_terms :
    ∀ t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok s out,
      parse.Input.params_within_fast_loop0_loop0 t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok s = Aeneas.Std.Result.ok out → out.1 = t := by
  partial_induct parse.Input.params_within_fast_loop0_loop0
  intro loop ih t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok s out h
  unwind h
  destruct_tuples
  all_goals (try inner_scan_terms)
  all_goals first
    | close_ok
    | (apply ih; assumption)

private theorem params_scan_terms' {t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok s} {out}
    (h : parse.Input.params_within_fast_loop0_loop0 t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok s = Aeneas.Std.Result.ok out) : out.1 = t := by
  exact params_scan_terms t e im im1 im2 i nz c v flat1 b v1 b1 v2 p p1 a i1 nm v3 hm nm1 v4 hm1 nm2 v5 o v6 b2 b3 o1 mv f b4 o2 enabled root decl_mask mask_id flat2 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id param_ok s out h

private theorem params_restore_frame :
    ∀ i root decl_mask mask_id flat1 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id s out,
      parse.Input.params_within_fast_loop0_loop1 i root decl_mask mask_id flat1 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id s = Result.ok out →
        restoreUniverseScopeCaches i out.1 = i := by
  partial_induct parse.Input.params_within_fast_loop0_loop1
  intro loop ih i root decl_mask mask_id flat1 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id s out h
  repeat' (scope_step h)
  all_goals first
    | (scope_return h; rfl)
    | exact universeScopeFrame_trans (ih _ _ _ _ _ _ _ _ _ _ _ _ _ h) rfl

private theorem params_restore_frame' {i root decl_mask mask_id flat1 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id s} {out}
    (h : parse.Input.params_within_fast_loop0_loop1 i root decl_mask mask_id flat1 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id s = Result.ok out) :
    restoreUniverseScopeCaches i out.1 = i :=
  params_restore_frame i root decl_mask mask_id flat1 nodes_len sv last_prev last_inter_id decl_mask1 last_leaf_id s out h

/-- The parameter scan updates its caches and preserves the term arenas. -/
theorem params_within_fast_scan_terms {i root decl_mask mask_id flat nodes_len sv
    last_prev last_inter_id last_leaf_mask last_leaf_id storage} {out}
    (run : parse.Input.params_within_fast_loop0_loop1 i root decl_mask mask_id flat nodes_len sv
      last_prev last_inter_id last_leaf_mask last_leaf_id storage = Result.ok out) :
    out.1.t = i.t :=
  restore_terms (params_restore_frame' run)

private theorem params_within_loop_frame (params : Slice U32) (root : U32) :
    ∀ (self : parse.Input) (decl_mask : U128) (iter : core.slice.iter.Iter U32) out,
      parse.Input.params_within_fast_loop0 params self root decl_mask iter = Result.ok out →
        restoreUniverseScopeCaches self (Sum.elim (fun x => x.2) id out) = self := by
  partial_induct parse.Input.params_within_fast_loop0
  intro loop ih self decl_mask iter out h
  repeat' (scope_step h level_param_bit_frame params_scan_terms' params_restore_frame')
  all_goals
    first
      | scope_return h
      | have hrec := ih _ _ _ _ h
    clear_steps
    try simp only [Sum.elim_inl, Sum.elim_inr, id_eq]
    restore_frames self
    first | rfl | (cases self; subst_vars; rfl) | close_restore

theorem params_within_fast_frame {self self' : parse.Input} {root : U32}
    {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = Result.ok (b, self')) :
    restoreUniverseScopeCaches self self' = self := by
  unfold parse.Input.params_within_fast at h
  obtain ⟨storage, -, h⟩ := bind_eq_ok h
  obtain ⟨poly, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨iter, -, h⟩ := bind_eq_ok h
    obtain ⟨out, run, h⟩ := bind_eq_ok h
    have frame := params_within_loop_frame params root self 0#u128 iter out run
    cases out with
    | inl q => cases Result.ok_injective h; exact frame
    | inr q => cases Result.ok_injective h; exact frame
  · cases Result.ok_injective h; rfl


end Layered.Check
