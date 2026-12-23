import Layered.Check.GenerateInnerCalls
import Layered.Check.GenerateInner
import LeapRefinement.Host.Transfer.Exclusive
import Model.ProofParts

/-! # Reply-parameterized `save_decls`, `with_restored_decls`, and `generate_inner`

Shared body-level definitions parameterizing `env.Environment.save_decls` by an explicit
`Arc::get_mut` reply (`DeclMapReply`), along with their extraction pins at `deviceReply` and
`generate_inner_calls_reply` (matching `Layered.Check.generate_inner_calls` at any `DeclMapReply`). -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Host.Transfer Leap.Refinement.Fixpoint Layered.Check

namespace Layered.Stateful

/-- An `Arc::get_mut` reply for the environment's declaration map `Arc<Map<u32, Arc<Decl>>>`. -/
abbrev DeclMapReply :=
  Option (storage.Map U32 (alloc.sync.Arc env.Decl)) ×
    (Option (storage.Map U32 (alloc.sync.Arc env.Decl)) →
      alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)))

/-- Proof-device reply of `FunsExternal.lean`: `alloc.sync.Arc.get_mut` is defined
unconditionally as `ok (some a, fun o => o.getD a)`, pinning every `*Reply` definition to
`Kernel.Funs` with zero hypothesis about `std`. -/
def deviceReply (ev : env.Environment) : DeclMapReply :=
  (some ev.decls, fun o => o.getD ev.decls)

theorem deviceReply_arcReplyOK (ev : env.Environment) : ArcReplyOK ev.decls (deviceReply ev) :=
  ⟨fun _ hx => ⟨(Option.some.inj hx).symm, fun _ => rfl⟩, fun h => nomatch h⟩

/-- Body-level step of `env.Environment.save_decls` at an arbitrary `Arc::get_mut` reply. -/
noncomputable def saveDeclsReply (ev : env.Environment) (reply : DeclMapReply) :
    Result (env.SavedDecls × env.Environment) := do
  let (o, get_mut_back) := reply
  match o with
  | none =>
    let (label, ml) ← env.MapLedger.hold ev.decls_ledger
    let a := get_mut_back none
    let a1 ← lift (alloc.sync.Arc.clone a)
    Result.ok ({ map := some a1, label }, { ev with decls := a, decls_ledger := ml })
  | some decls =>
    let decls1 ←
      storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash decls
    let i ← lift (Std.Usize.wrapping_add ev.saved_decls_undo 1#usize)
    let a := get_mut_back (some decls1)
    Result.ok ({ map := none, label := ev.decls_ledger.label },
      { ev with decls := a, saved_decls_undo := i })

/-- Extraction pin: `env.Environment.save_decls` factors through `saveDeclsReply` at its
`Arc.get_mut` bind. -/
theorem save_decls_eq_bind_reply (ev : env.Environment) :
    env.Environment.save_decls ev =
      (alloc.sync.Arc.get_mut alloc.alloc.Global ev.decls) >>= saveDeclsReply ev := by
  unfold env.Environment.save_decls saveDeclsReply
  rfl

theorem save_decls_at_device (ev : env.Environment) :
    env.Environment.save_decls ev = saveDeclsReply ev (deviceReply ev) := by
  unfold env.Environment.save_decls saveDeclsReply deviceReply
  rw [alloc.sync.Arc.get_mut.eq_source]
  simp [alloc.sync.Arc.get_mut.source]

/-- Any `saveDeclsReply` at a legal `ArcReplyOK` reply satisfies `Layered.Check.SaveDeclsStep`. -/
theorem save_decls_step_of_reply {ev out : env.Environment} {saved : env.SavedDecls}
    {reply : DeclMapReply} (hreply : ArcReplyOK ev.decls reply)
    (h : saveDeclsReply ev reply = Result.ok (saved, out)) :
    SaveDeclsStep ev saved out := by
  rcases reply with ⟨o, back⟩
  refine ⟨o, back, ?_, h⟩
  cases o with
  | none => exact .inl ⟨rfl, hreply.2 rfl⟩
  | some m => exact .inr ⟨congrArg some (hreply.1 m rfl).1, (hreply.1 m rfl).2⟩

/-- `env.MapLedger.hold` always strictly changes the ledger (either appending a holder or
incrementing an existing holder's count). -/
theorem mapLedger_hold_ne {ml ml' : env.MapLedger} {label : U64}
    (h : env.MapLedger.hold ml = Result.ok (label, ml')) : ml' ≠ ml := by
  unfold env.MapLedger.hold at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro heq
    have hlen : v.val.length = ml.holders.val.length := congrArg (fun m => m.holders.val.length) heq
    rw [Layered.Nbe.vec_push hv, List.length_append, List.length_singleton] at hlen
    omega
  | some i =>
    obtain ⟨⟨_, i1⟩, hix, h⟩ := bind_eq_ok h
    obtain ⟨o1, hadd, h⟩ := bind_eq_ok h
    obtain ⟨i2, hexp, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨i3, _⟩, back⟩, hmut, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro heq
    have hval : (back (i3, i2)).val = ml.holders.val := congrArg (fun m => m.holders.val) heq
    have hget := Layered.Nbe.vec_index hix
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    rw [alloc.vec.Vec.index_mut_slice_index] at hmut
    unfold alloc.vec.Vec.index_mut_usize at hmut
    obtain ⟨_, _, hmut⟩ := bind_eq_ok hmut
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hmut)
    rw [alloc.vec.Vec.set_val_eq] at hval
    have same := congrArg (fun l => l[i.val]?) hval
    simp only [List.getElem?_set_self hlt, hget, Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨_, rfl⟩ := same
    simp only [lift] at hadd
    cases Result.ok_injective hadd
    have added := core.num.checked_add_UScalar_bv_spec i2 1#usize
    unfold core.option.Option.expect at hexp
    cases sum : i2.checked_add 1#usize with
    | none => rw [sum] at hexp; simp at hexp
    | some _ =>
      rw [sum] at hexp
      cases Result.ok_injective hexp
      rw [show core.num.checked_add_UScalar i2 1#usize = some i2 from sum] at added
      have := added.2.1
      simp at this

/-- Any successful `saveDeclsReply` produces an environment strictly distinct from its input
(either `decls_ledger` changed via `MapLedger.hold` or `saved_decls_undo` incremented by 1). -/
theorem save_decls_reply_ne {ev out : env.Environment} {saved : env.SavedDecls}
    {reply : DeclMapReply} (h : saveDeclsReply ev reply = Result.ok (saved, out)) :
    out ≠ ev := by
  rcases reply with ⟨o, back⟩
  unfold saveDeclsReply at h
  cases o with
  | none =>
    obtain ⟨⟨label, ml⟩, hhold, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro heq
    exact mapLedger_hold_ne hhold (congrArg env.Environment.decls_ledger heq)
  | some decls =>
    obtain ⟨decls1, _, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro heq
    have hu : i = ev.saved_decls_undo := congrArg env.Environment.saved_decls_undo heq
    simp only [lift] at hi
    cases Result.ok_injective hi
    have hval : (Usize.wrapping_add ev.saved_decls_undo 1#usize).val = ev.saved_decls_undo.val :=
      congrArg UScalar.val hu
    have hsz : 1 < UScalar.size .Usize := (1#usize).hSize
    have hwrap : (ev.saved_decls_undo.val + 1) % UScalar.size .Usize = ev.saved_decls_undo.val := by
      rw [Usize.wrapping_add_val_eq] at hval
      exact hval
    have hlt : ev.saved_decls_undo.val < UScalar.size .Usize := ev.saved_decls_undo.hSize
    by_cases htop : ev.saved_decls_undo.val + 1 < UScalar.size .Usize
    · rw [Nat.mod_eq_of_lt htop] at hwrap; omega
    · have heqTop : ev.saved_decls_undo.val + 1 = UScalar.size .Usize := by omega
      rw [heqTop, Nat.mod_self] at hwrap
      omega

/-- Body-level monadic unfolding of
`parse.Input.with_restored_decls0VecVecOptionPairU32Usizegenerate_innerclosure_5` at a single
`Arc::get_mut` reply. -/
noncomputable def withRestoredDeclsReply (reply : DeclMapReply) (self : parse.Input)
    (f : inductive.generate_inner.closure_5) :
    Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Option (Std.U32 × Std.Usize))))
      (error_ast.Error error.Diagnostic)) × parse.Input × inductive.generate_inner.closure_5) := do
  let (s, s1, s2, _, c, v, b, v1, v2, v3, v4, i) := f
  let (saved, e) ← saveDeclsReply self.env reply
  let saved_written ← env.Environment.written_len e
  let (r, self1, c1) ←
    parse.Input.guarded0VecVecOptionPairU32Usizegenerate_innerclosure_5 { self with env := e } f
  let e1 ← env.Environment.restore_decls self1.env saved
  let e2 ← env.Environment.truncate_writes e1 saved_written
  let self2 ← parse.views.Input.refresh_context { self1 with env := e2 } false
  let (_, _, _, s3, _, _, _, _, _, _, _, _) := c1
  Result.ok (r, self2, (s, s1, s2, s3, c, v, b, v1, v2, v3, v4, i))

theorem with_restored_decls_eq_deviceReply (self : parse.Input)
    (f : inductive.generate_inner.closure_5) :
    withRestoredDeclsReply (deviceReply self.env) self f =
      parse.Input.with_restored_decls0VecVecOptionPairU32Usizegenerate_innerclosure_5 self f := by
  rcases f with ⟨s, s1, s2, s0, c, v, b, v1, v2, v3, v4, i⟩
  unfold withRestoredDeclsReply
  erw [parse.Input.with_restored_decls0VecVecOptionPairU32Usizegenerate_innerclosure_5.eq_def]
  rw [save_decls_at_device]

/-- Body of `inductive.generate_inner` with its `with_restored_decls` call, at the terms of the former check,
as a parameter. -/
noncomputable def generateInnerWith
    (restored : term.Terms → inductive.generate_inner.closure_5 →
      Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Option (Std.U32 × Std.Usize))))
        (error_ast.Error error.Diagnostic)) × parse.Input × inductive.generate_inner.closure_5))
    (input : parse.Input) (config : limits.Config)
    (checks : nbe.Store) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice Std.U32) :
    Result ((core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Std.U32 ×
      (alloc.vec.Vec Std.U32)) (error_ast.Error error.Diagnostic)) × parse.Input × nbe.Store) := do
  let i ← core.slice.Slice.iter inds
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
      inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32
      i ()
  let names ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
      inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32)
      (core.iter.traits.collect.FromIteratorVec Std.U32) m
  let i1 ← Slice.index_usize inds 0#usize
  let i2 ← Slice.index_usize inds 0#usize
  let ps ← alloc.vec.CloneVec.clone core.clone.CloneU32 i2.d.params
  let s := alloc.vec.Vec.deref ps
  let (levels, t) ← term.Terms.param_levels input.t s
  let i3 ← Slice.index_usize inds 0#usize
  let context ← parse.views.Input.context { input with t }
  let c ← lift (alloc.sync.Arc.deref context)
  let (store, _) ← parse.Input.stage_store { input with t } checks c
  let (t1, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault t
  let c1 ← lift (alloc.sync.Arc.deref context)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 ps
  let ck ← check.Checker.with_safety config t1 input.env c1 store v i3.d.unsafe_
  let (result, ck1, params) ←
    inductive.check_formers_and_domains ck inds ctors i1.params (alloc.vec.Vec.new Std.U32)
  let s1 ← nbe.Engine.impl.locals ck1.en
  let saved_locals ← alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × (Option Std.U32))) s1
  let saved_binders ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U32)) ck1.en.local_binders
  let (t2, checks1) ← check.Checker.into_parts ck1
  let r ←
    core.result.Result.map_err
      inductive.generate_inner.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
      result ({ input with t := t2 }, inds, ctors, recnames)
  match r with
  | core.result.Result.Ok val =>
    let (result1, index_levels) := val
    let s2 := alloc.vec.Vec.deref names
    let recursive ← inductive.has_recursive_ctor t2 input.env ctors s2
    let r1 ← inductive.init_projs_eta inds recursive
    let r2 ←
      core.result.Result.map_err
        inductive.generate_inner.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
        r1 ({ input with t := t2 }, inds, ctors, recnames)
    match r2 with
    | core.result.Result.Ok _ =>
      let r3 ← inductive.init_k_target t2 inds ctors result1
      let r4 ←
        core.result.Result.map_err
          inductive.generate_inner.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
          r3 ({ input with t := t2 }, inds, ctors, recnames)
      match r4 with
      | core.result.Result.Ok _ =>
        let r5 ← inductive.check_large_elim t2 inds result1
        let r6 ←
          core.result.Result.map_err
            inductive.generate_inner.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
            r5 ({ input with t := t2 }, inds, ctors, recnames)
        match r6 with
        | core.result.Result.Ok _ =>
          let (checked, input1, c2) ←
            restored t2
              (inds, ctors, recnames, checks1, config, ps, i3.d.unsafe_, saved_locals,
              saved_binders, params, levels, result1)
          let (_, _, _, checks2, _, _, _, _, _, _, _, _) := c2
          let checks3 ← nbe.Store.reset_keeping_verdicts checks2
          match checked with
          | core.result.Result.Ok val1 =>
            let s3 := alloc.vec.Vec.deref names
            let s4 := alloc.vec.Vec.deref index_levels
            let (r7, input2) ←
              inductive.declare_checked_inductives input1 inds ctors s3 recursive result1 s4
            let r8 ←
              core.result.Result.map_err
                inductive.generate_inner.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                r7 (input2, inds, ctors, recnames)
            match r8 with
            | core.result.Result.Ok _ =>
              let (r9, input3) ← inductive.declare_constructors input2 ctors i1.params
              let r10 ←
                core.result.Result.map_err
                  inductive.generate_inner.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                  r9 (input3, inds, ctors, recnames)
              match r10 with
              | core.result.Result.Ok _ =>
                let i4 ← Slice.index_usize inds 0#usize
                let i5 ← Slice.index_usize inds 0#usize
                let recps ← alloc.vec.CloneVec.clone core.clone.CloneU32 ps
                let (input4, recps1, elim) ←
                  if i4.has_large_elim
                  then
                    do
                    let s5 := alloc.vec.Vec.deref ps
                    let (n, e) ← inductive.fresh_universe input3.env s5
                    let recps2 ← alloc.vec.Vec.insert recps 0#usize n
                    let (elim1, t3) ← term.Terms.level input3.t (level_ast.Univ.Param n)
                    Result.ok ({ input3 with t := t3, env := e }, recps2, elim1)
                  else Result.ok (input3, recps, 0#u32)
                let context1 ← parse.views.Input.context input4
                let c3 ← lift (alloc.sync.Arc.deref context1)
                let (store1, _) ← parse.Input.stage_store input4 checks3 c3
                let (t3, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault input4.t
                let c4 ← lift (alloc.sync.Arc.deref context1)
                let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 recps1
                let ck2 ← check.Checker.with_safety config t3 input4.env c4 store1 v1 i3.d.unsafe_
                let s5 := alloc.vec.Vec.deref val1
                let s6 := alloc.vec.Vec.deref recps1
                let s7 := alloc.vec.Vec.deref levels
                let (generated, ck3) ←
                  inductive.recursor_declarations ck2 inds ctors s5 recnames s6 s7 i5.is_k
                    i4.has_large_elim elim
                let (t4, checks4) ← check.Checker.into_parts ck3
                let r11 ←
                  core.result.Result.map_err
                    inductive.generate_inner.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                    generated ({ input4 with t := t4 }, inds, ctors, recnames)
                match r11 with
                | core.result.Result.Ok val2 =>
                  let a ← parse.views.Input.context { input4 with t := t4 }
                  let c5 ← lift (alloc.sync.Arc.deref a)
                  let known ← synthetic.Context.impl.known c5
                  let s8 := alloc.vec.Vec.deref val2
                  let r12 ← inductive.dependencies.check { input4 with t := t4 } known inds ctors s8
                  let r13 ←
                    core.result.Result.map_err
                      inductive.generate_inner.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                      r12 ({ input4 with t := t4 }, inds, ctors, recnames)
                  match r13 with
                  | core.result.Result.Ok _ =>
                    let s9 := alloc.vec.Vec.deref val2
                    let v2 ← inductive.without_rules s9
                    let s10 := alloc.vec.Vec.deref v2
                    let (r14, input5) ← inductive.declare { input4 with t := t4 } s10
                    let r15 ←
                      core.result.Result.map_err
                        inductive.generate_inner.closure_10.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                        r14 (input5, inds, ctors, recnames)
                    match r15 with
                    | core.result.Result.Ok _ =>
                      let s11 := alloc.vec.Vec.deref val2
                      let (r16, input6, checks5) ←
                        inductive.check_computation_rules input5 config checks4 s11
                      let r17 ←
                        core.result.Result.map_err
                          inductive.generate_inner.closure_11.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                          r16 (input6, inds, ctors, recnames)
                      match r17 with
                      | core.result.Result.Ok _ =>
                        let s12 := alloc.vec.Vec.deref val2
                        let (input7, checks6) ← inductive.install_rules input6 checks5 s12
                        Result.ok (core.result.Result.Ok (val2, recursive, result1, index_levels),
                          input7, checks6)
                      | core.result.Result.Err e =>
                        Result.ok (core.result.Result.Err e, input6, checks5)
                    | core.result.Result.Err e =>
                      Result.ok (core.result.Result.Err e, input5, checks4)
                  | core.result.Result.Err e =>
                    Result.ok (core.result.Result.Err e, { input4 with t := t4 }, checks4)
                | core.result.Result.Err e =>
                  Result.ok (core.result.Result.Err e, { input4 with t := t4 }, checks4)
              | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input3, checks3)
            | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input2, checks3)
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input1, checks3)
        | core.result.Result.Err e =>
          Result.ok (core.result.Result.Err e, { input with t := t2 }, checks1)
      | core.result.Result.Err e =>
        Result.ok (core.result.Result.Err e, { input with t := t2 }, checks1)
    | core.result.Result.Err e =>
      Result.ok (core.result.Result.Err e, { input with t := t2 }, checks1)
  | core.result.Result.Err e =>
    Result.ok (core.result.Result.Err e, { input with t := t2 }, checks1)

/-- `inductive.generate_inner` with its `with_restored_decls` call at the reply `reply`. -/
noncomputable def generateInnerReply (reply : DeclMapReply) (input : parse.Input) (config : limits.Config)
    (checks : nbe.Store) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice Std.U32) :
    Result ((core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Std.U32 ×
      (alloc.vec.Vec Std.U32)) (error_ast.Error error.Diagnostic)) × parse.Input × nbe.Store) :=
  generateInnerWith (fun terms => withRestoredDeclsReply reply { input with t := terms }) input config checks
    inds ctors recnames

private theorem with_restored_decls_at_device (input : parse.Input) (terms : term.Terms)
    (f : inductive.generate_inner.closure_5) :
    withRestoredDeclsReply (deviceReply input.env) { input with t := terms } f =
      parse.Input.with_restored_decls0VecVecOptionPairU32Usizegenerate_innerclosure_5
        { input with t := terms } f :=
  with_restored_decls_eq_deviceReply { input with t := terms } f

theorem generate_inner_eq_deviceReply (input : parse.Input) (config : limits.Config)
    (checks : nbe.Store) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice Std.U32) :
    generateInnerReply (deviceReply input.env) input config checks inds ctors recnames =
      inductive.generate_inner input config checks inds ctors recnames := by
  unfold generateInnerReply
  rw [funext fun terms => funext (with_restored_decls_at_device input terms)]
  rfl

/-- Reply-parameterized `inductive.generate` (definitionally `generateInnerReply`). -/
noncomputable def generateReply (reply : DeclMapReply) (input : parse.Input) (config : limits.Config)
    (checks : nbe.Store) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice Std.U32) :
    Result ((core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Std.U32 ×
      (alloc.vec.Vec Std.U32)) (error_ast.Error error.Diagnostic)) × parse.Input × nbe.Store) :=
  generateInnerReply reply input config checks inds ctors recnames

theorem generate_eq_deviceReply (input : parse.Input) (config : limits.Config)
    (checks : nbe.Store) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice Std.U32) :
    generateReply (deviceReply input.env) input config checks inds ctors recnames =
      inductive.generate input config checks inds ctors recnames :=
  generate_inner_eq_deviceReply input config checks inds ctors recnames

/-- Reply-parameterized `inductive.generate_auxiliary`. -/
noncomputable def generateAuxiliaryReply (reply : DeclMapReply) (input : parse.Input) (config : limits.Config)
    (checks : nbe.Store) (nested : inductive.Nested) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (auxrecnames : Slice Std.U32)
    (recmap : Slice (Std.U32 × Std.U32)) :
    Result ((core.result.Result (Bool × Std.U32 × (alloc.vec.Vec Std.U32) ×
      (alloc.vec.Vec env.Decl)) (error_ast.Error error.Diagnostic)) × parse.Input × nbe.Store) := do
  let s := alloc.vec.Vec.deref nested.inds
  let s1 := alloc.vec.Vec.deref nested.ctors
  let (r, input1, checks1) ← generateReply reply input config checks s s1 auxrecnames
  let r1 ←
    core.result.Result.map_err
      inductive.generate_auxiliary.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
      r (nested, input1, inds, ctors)
  match r1 with
  | core.result.Result.Ok val =>
    let (generated, recursive, result, index_levels) := val
    let s2 := alloc.vec.Vec.deref index_levels
    let (r2, input2) ← inductive.Nested.check_container_levels nested input1 result s2
    match r2 with
    | core.result.Result.Ok _ =>
      let i := Slice.len inds
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) index_levels
          { «end» := i }
      let index_levels1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s3
      let (r3, input3) ← inductive.Nested.restore_recursors nested input2 generated recmap
      let r4 ←
        core.result.Result.map_err
          inductive.generate_auxiliary.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
          r3 (input3, nested, auxrecnames)
      match r4 with
      | core.result.Result.Ok val1 =>
        Result.ok (core.result.Result.Ok (recursive, result, index_levels1, val1), input3, checks1)
      | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input3, checks1)
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input2, checks1)
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input1, checks1)

theorem generate_auxiliary_eq_deviceReply (input : parse.Input) (config : limits.Config)
    (checks : nbe.Store) (nested : inductive.Nested) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (auxrecnames : Slice Std.U32)
    (recmap : Slice (Std.U32 × Std.U32)) :
    generateAuxiliaryReply (deviceReply input.env) input config checks nested inds ctors
        auxrecnames recmap =
      inductive.generate_auxiliary input config checks nested inds ctors auxrecnames recmap := by
  unfold generateAuxiliaryReply inductive.generate_auxiliary
  simp only [generate_eq_deviceReply]
  rfl

private theorem generate_auxiliary_at_device (s : parse.Input) (ev : env.Environment)
    (config : limits.Config) (checks : nbe.Store) (nested : inductive.Nested)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (auxrecnames : Slice Std.U32)
    (recmap : Slice (Std.U32 × Std.U32)) :
    generateAuxiliaryReply (deviceReply ev) { s with env := ev, transaction_failed := true } config checks
        nested inds ctors auxrecnames recmap =
      inductive.generate_auxiliary { s with env := ev, transaction_failed := true } config checks nested inds
        ctors auxrecnames recmap :=
  generate_auxiliary_eq_deviceReply { s with env := ev, transaction_failed := true } config checks nested
    inds ctors auxrecnames recmap

/-- Body-level monadic unfolding of the monomorphized
`parse.Input.with_saved_decls0TupleBoolU32VecU32VecDeclgenerate_nestedclosure_1` parameterized by
`reply : env.Environment → DeclMapReply` (used both for the outer `save_decls` at `s.env` and the
inner `with_restored_decls` at `e`). -/
noncomputable def withSavedDeclsGenAuxReply (reply : env.Environment → DeclMapReply) (s : parse.Input)
    (cap : inductive.generate_nested.closure_1) :
    Result ((core.result.Result (Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)) × parse.Input × inductive.generate_nested.closure_1) := do
  let (config, checks, nested, inds, ctors, auxrecnames, recmap) := cap
  let (saved, e) ← saveDeclsReply s.env (reply s.env)
  let (r, s1, checks1) ←
    generateAuxiliaryReply (reply e) { s with env := e, transaction_failed := true } config checks
      nested inds ctors (alloc.vec.Vec.deref auxrecnames) (alloc.vec.Vec.deref recmap)
  let s1 := { s1 with transaction_failed := s.transaction_failed }
  match r with
  | .Ok _ =>
    let e1 ← env.Environment.restore_decls s1.env saved
    let s2 ← parse.views.Input.refresh_context { s1 with env := e1 } false
    Result.ok (r, s2, (config, checks1, nested, inds, ctors, auxrecnames, recmap))
  | .Err _ =>
    let e1 ← env.Environment.discard_decls s1.env saved
    Result.ok (r, { s1 with env := e1 }, (config, checks1, nested, inds, ctors, auxrecnames, recmap))

private theorem uncurry_eq {α β γ : Type} (f : α → β → γ) : uncurry f = fun p => f p.1 p.2 := by
  funext p
  obtain ⟨a, b⟩ := p
  rfl

theorem with_saved_decls_gen_aux_eq_deviceReply (s : parse.Input)
    (cap : inductive.generate_nested.closure_1) :
    withSavedDeclsGenAuxReply deviceReply s cap =
      parse.Input.with_saved_decls0TupleBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap := by
  obtain ⟨config, checks, nested, inds, ctors, names, map⟩ := cap
  unfold withSavedDeclsGenAuxReply
  erw [parse.Input.with_saved_decls0TupleBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_def]
  rw [save_decls_at_device]
  simp only [parse.Input.guarded0TupleBoolU32VecU32VecDeclgenerate_nestedclosure_1,
    inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7InputResultTupleBoolU32VecU32VecDeclErrorDiagnostic.call_once,
    core.mem.replace, uncurry_eq, generate_auxiliary_at_device, Std.bind_assoc, bind_ok]
  congr 1

private theorem map_err_ok_eq_reply {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {r : core.result.Result T E} {op : O} {v : T}
    (h : core.result.Result.map_err inst r op = Result.ok (.Ok v)) : r = .Ok v := by
  unfold core.result.Result.map_err at h
  cases r with
  | Ok x => cases Result.ok_injective h; rfl
  | Err e => obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h

private theorem collected_former_names {inds : Slice inductive.Ind} {table : alloc.vec.Vec U32}
    (h : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
        inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32)
      (core.iter.traits.collect.FromIteratorVec U32) { iter := { slice := inds, i := 0 }, f := () } =
        Result.ok table) :
    table.val = inds.val.map (·.d.name) := by
  have collected := collect_map_slice (g := fun x : inductive.Ind => x.d.name) (fun _ _ => ⟨_, rfl⟩) h
  simpa [sliceRest] using collected

open scoped Model.ProofParts

start_proof generate_inner_calls_reply_parts {cfg : limits.Config} {reply : DeclMapReply} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names decls recursive result indexLevels}
    (run : generateInnerReply reply inp cfg checks inds ctors names =
      Result.ok (.Ok (decls, recursive, result, indexLevels), out, checksOut)) :
    ∃ t i ps levels formerParams local1 binders1 formCtorNames shapes recPs elim,
      ∃ p1 : PackageCapture { inp with t } checks, ∃ ck1 end1 t2 checks1,
      ∃ saved evSaved savedWritten tempInp,
      ∃ p2 : PackageCapture tempInp checks1,
      ∃ ck2 end2 t4 checks2 restored truncated inp1 checks3 before2 before3 t7 e7,
      ∃ p3 : PackageCapture { before3 with t := t7, env := e7 } checks3,
      ∃ ck3 end3 t9 checks4 depCtx known without declared checked rulesChecks,
      Slice.index_usize inds 0#usize = Result.ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = Result.ok (levels, t) ∧
      check.Checker.with_safety cfg t inp.env p1.ctx p1.selected ps i.d.unsafe_ = Result.ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), end1, formerParams) ∧
      check.Checker.into_parts end1 = Result.ok (t2, checks1) ∧
      inductive.has_recursive_ctor t2 inp.env ctors (alloc.vec.Vec.deref formCtorNames) = Result.ok recursive ∧
      inductive.init_projs_eta inds recursive = Result.ok (.Ok ()) ∧
      inductive.init_k_target t2 inds ctors result = Result.ok (.Ok ()) ∧
      inductive.check_large_elim t2 inds result = Result.ok (.Ok ()) ∧
      saveDeclsReply inp.env reply = Result.ok (saved, evSaved) ∧
      env.Environment.written_len evSaved = Result.ok savedWritten ∧
      inductive.declare_inductive_formers_as_axioms
        { inp with t := t2, env := evSaved, transaction_failed := true } inds = Result.ok (.Ok (), tempInp) ∧
      check.Checker.continuing cfg tempInp.t tempInp.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 =
        Result.ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result i.is_impredicative .Positive = Result.ok (.Ok shapes, end2) ∧
      check.Checker.into_parts end2 = Result.ok (t4, checks2) ∧
      inductive.check_eta_certified_shape inds (alloc.vec.Vec.deref shapes) = Result.ok (.Ok ()) ∧
      env.Environment.restore_decls tempInp.env saved = Result.ok restored ∧
      env.Environment.truncate_writes restored savedWritten = Result.ok truncated ∧
      parse.views.Input.refresh_context
        { tempInp with t := t4, transaction_failed := inp.transaction_failed, env := truncated } false =
        Result.ok inp1 ∧
      nbe.Store.reset_keeping_verdicts checks2 = Result.ok checks3 ∧
      inductive.declare_checked_inductives inp1 inds ctors (alloc.vec.Vec.deref formCtorNames)
        recursive result (alloc.vec.Vec.deref indexLevels) = Result.ok (.Ok (), before2) ∧
      inductive.declare_constructors before2 ctors i.params = Result.ok (.Ok (), before3) ∧
      (if i.has_large_elim then do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)
        else Result.ok (before3.t, before3.env, ps, 0#u32)) = Result.ok (t7, e7, recPs, elim) ∧
      check.Checker.with_safety cfg t7 e7 p3.ctx p3.selected recPs i.d.unsafe_ = Result.ok ck3 ∧
      inductive.recursor_declarations ck3 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) i.is_k i.has_large_elim elim =
        Result.ok (.Ok decls, end3) ∧
      check.Checker.into_parts end3 = Result.ok (t9, checks4) ∧
      parse.views.Input.context { before3 with t := t9, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := t9, env := e7 } known inds ctors (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := t9, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared cfg checks4 (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut) := by
  unfold generateInnerReply generateInnerWith at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default] at run
  obtain ⟨table, collectEq, run⟩ := bind_eq_ok run
  obtain ⟨i, at0, run⟩ := bind_eq_ok run
  simp only [at0, bind_ok] at run
  obtain ⟨ps, clone0, run⟩ := bind_eq_ok run
  obtain ⟨⟨levels, t⟩, paramsEq, run⟩ := bind_eq_ok run
  obtain ⟨ctx1, capEq1, run⟩ := bind_eq_ok run
  obtain ⟨⟨store1, take1⟩, sel1, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms1, empty1⟩, termsEq1, run⟩ := bind_eq_ok run
  have termsSame1 := take_terms termsEq1
  subst terms1
  obtain ⟨vp1, clone1, run⟩ := bind_eq_ok run
  obtain ⟨ck1, open1, run⟩ := bind_eq_ok run
  obtain ⟨⟨r1, end1, params⟩, formers, run⟩ := bind_eq_ok run
  obtain ⟨ls, lsEq1, run⟩ := bind_eq_ok run
  obtain ⟨local1, localEq1, run⟩ := bind_eq_ok run
  obtain ⟨bs1, bsEq1, run⟩ := bind_eq_ok run
  obtain ⟨⟨t2, checks1⟩, partsEq1, run⟩ := bind_eq_ok run
  obtain ⟨r1m, mapEq1, run⟩ := bind_eq_ok run
  obtain ⟨v1, rfl⟩ : ∃ v1, r1m = .Ok v1 := by
    cases r1m with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok v1 => exact ⟨v1, rfl⟩
  have hr1 : r1 = .Ok v1 := map_err_ok_eq_reply mapEq1
  rw [hr1] at formers
  rcases v1 with ⟨res, ils⟩
  obtain ⟨rec, recursiveEq, run⟩ := bind_eq_ok run
  obtain ⟨rProjs, projsEq, run⟩ := bind_eq_ok run
  obtain ⟨rProjsM, mapProjs, run⟩ := bind_eq_ok run
  obtain ⟨uProjs, rfl⟩ : ∃ uProjs, rProjsM = .Ok uProjs := by
    cases rProjsM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok uProjs => exact ⟨uProjs, rfl⟩
  cases uProjs
  have hrProjs : rProjs = .Ok () := map_err_ok_eq_reply mapProjs
  rw [hrProjs] at projsEq
  obtain ⟨rK, kEq, run⟩ := bind_eq_ok run
  obtain ⟨rKM, mapK, run⟩ := bind_eq_ok run
  obtain ⟨uK, rfl⟩ : ∃ uK, rKM = .Ok uK := by
    cases rKM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok uK => exact ⟨uK, rfl⟩
  cases uK
  have hrK : rK = .Ok () := map_err_ok_eq_reply mapK
  rw [hrK] at kEq
  obtain ⟨rLE, leEq, run⟩ := bind_eq_ok run
  obtain ⟨rLEM, mapLE, run⟩ := bind_eq_ok run
  obtain ⟨uLE, rfl⟩ : ∃ uLE, rLEM = .Ok uLE := by
    cases rLEM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok uLE => exact ⟨uLE, rfl⟩
  cases uLE
  have hrLE : rLE = .Ok () := map_err_ok_eq_reply mapLE
  rw [hrLE] at leEq
  obtain ⟨⟨checked, inp1, capOut⟩, withRestored, run⟩ := bind_eq_ok run
  obtain ⟨checks3, resetEq, run⟩ := bind_eq_ok run
  obtain ⟨shapes, rfl⟩ : ∃ shapes, checked = .Ok shapes := by
    cases checked with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok shapes => exact ⟨shapes, rfl⟩
  clear * - cfg reply inp out checks checksOut inds ctors names decls recursive result indexLevels run table collectEq i at0 ps clone0 levels t paramsEq ctx1 store1 take1 capEq1 sel1 clone1 ck1 open1 end1 params formers ls lsEq1 local1 localEq1 bs1 bsEq1 t2 checks1 partsEq1 rec recursiveEq projsEq kEq leEq inp1 capOut withRestored checks3 resetEq shapes res ils

resume_proof generate_inner_calls_reply_parts := by
  -- unpack `with_restored_decls`, then `guarded`, then `closure_5`
  unfold withRestoredDeclsReply at withRestored
  obtain ⟨⟨saved, evSaved⟩, saveEq, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨savedWritten, writtenEq, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨⟨rGuard, self1, c1⟩, hGuard, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨restored, restoreEq, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨truncated, truncEq, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨inp1', refreshEq, withRestored⟩ := bind_eq_ok withRestored
  have hEqW := Result.ok_injective withRestored
  simp only [Prod.mk.injEq] at hEqW
  obtain ⟨rfl, rfl, rfl⟩ := hEqW
  unfold parse.Input.guarded0VecVecOptionPairU32Usizegenerate_innerclosure_5 at hGuard
  simp only [core.mem.replace] at hGuard
  obtain ⟨⟨rCl, cCl, selfCl⟩, hCl, hGuard⟩ := bind_eq_ok hGuard
  have hEqG := Result.ok_injective hGuard
  simp only [Prod.mk.injEq] at hEqG
  obtain ⟨rfl, rfl, rfl⟩ := hEqG
  unfold inductive.generate_inner.closure_5.Insts.CoreOpsFunctionFnOnceTupleMut10InputResultVecVecOptionPairU32UsizeErrorDiagnostic.call_once
    at hCl
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at hCl
  obtain ⟨⟨rAx, tempInp⟩, axiomsEq, hCl⟩ := bind_eq_ok hCl
  obtain ⟨rAxM, mapAx, hCl⟩ := bind_eq_ok hCl
  obtain ⟨uAx, rfl⟩ : ∃ uAx, rAxM = .Ok uAx := by
    cases rAxM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hCl)).1
    | Ok uAx => exact ⟨uAx, rfl⟩
  cases uAx
  have hrAx : rAx = .Ok () := map_err_ok_eq_reply mapAx
  obtain ⟨ctx2, capEq2, hCl⟩ := bind_eq_ok hCl
  obtain ⟨⟨store2, take2⟩, sel2, hCl⟩ := bind_eq_ok hCl
  obtain ⟨⟨terms2, empty2⟩, termsEq2, hCl⟩ := bind_eq_ok hCl
  have termsSame2 := take_terms termsEq2
  rw [termsSame2] at hCl
  obtain ⟨vp2, clone2, hCl⟩ := bind_eq_ok hCl
  obtain ⟨ck2, open2, hCl⟩ := bind_eq_ok hCl
  simp only [at0, bind_ok] at hCl
  obtain ⟨⟨rCtor, end2⟩, ctorsEq, hCl⟩ := bind_eq_ok hCl
  obtain ⟨⟨t4, checks2⟩, partsEq2, hCl⟩ := bind_eq_ok hCl
  obtain ⟨rCtorM, mapCtor, hCl⟩ := bind_eq_ok hCl
  obtain ⟨shapes', rfl⟩ : ∃ shapes', rCtorM = .Ok shapes' := by
    cases rCtorM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hCl)).1
    | Ok shapes' => exact ⟨shapes', rfl⟩
  have hrCtor : rCtor = .Ok shapes' := map_err_ok_eq_reply mapCtor
  rw [hrCtor] at ctorsEq
  obtain ⟨rEta, etaEq, hCl⟩ := bind_eq_ok hCl
  obtain ⟨rEtaM, mapEta, hCl⟩ := bind_eq_ok hCl
  obtain ⟨uEta, rfl⟩ : ∃ uEta, rEtaM = .Ok uEta := by
    cases rEtaM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hCl)).1
    | Ok uEta => exact ⟨uEta, rfl⟩
  cases uEta
  have hrEta : rEta = .Ok () := map_err_ok_eq_reply mapEta
  rw [hrEta] at etaEq
  have hEqC := Result.ok_injective hCl
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEqC
  obtain ⟨hShapes, rfl, rfl⟩ := hEqC
  subst shapes'
  dsimp only at resetEq
  clear * - cfg reply inp out checks checksOut inds ctors names decls recursive result indexLevels run table collectEq i at0 ps clone0 levels t paramsEq ctx1 store1 take1 capEq1 sel1 clone1 ck1 open1 end1 params formers ls lsEq1 local1 localEq1 bs1 bsEq1 t2 checks1 partsEq1 rec recursiveEq projsEq kEq leEq saved evSaved saveEq savedWritten writtenEq tempInp axiomsEq hrAx ctx2 capEq2 store2 take2 sel2 clone2 ck2 open2 end2 ctorsEq t4 checks2 partsEq2 etaEq restored restoreEq truncated truncEq inp1 refreshEq checks3 resetEq shapes res ils

resume_proof generate_inner_calls_reply_parts := by
  obtain ⟨⟨d2, before2⟩, declare2, run⟩ := bind_eq_ok run
  obtain ⟨d2m, mapD2, run⟩ := bind_eq_ok run
  obtain ⟨u2, rfl⟩ : ∃ u2, d2m = .Ok u2 := by
    cases d2m with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok u2 => exact ⟨u2, rfl⟩
  cases u2
  have hd2 : d2 = .Ok () := map_err_ok_eq_reply mapD2
  rw [hd2] at declare2
  obtain ⟨⟨d3, before3⟩, declare3, run⟩ := bind_eq_ok run
  obtain ⟨d3m, mapD3, run⟩ := bind_eq_ok run
  obtain ⟨u3, rfl⟩ : ∃ u3, d3m = .Ok u3 := by
    cases d3m with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok u3 => exact ⟨u3, rfl⟩
  cases u3
  have hd3 : d3 = .Ok () := map_err_ok_eq_reply mapD3
  rw [hd3] at declare3
  obtain ⟨rp0, cloneRps, run⟩ := bind_eq_ok run
  obtain ⟨⟨input7, rps, elim⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨t7, e7, rfl, branch⟩ : ∃ t7 e7, input7 = { before3 with t := t7, env := e7 } ∧
      (if i.has_large_elim then do
        let (n, e) ← inductive.fresh_universe before3.env ps.deref
        let recps ← alloc.vec.Vec.insert rp0 0#usize n
        let (level, t) ← term.Terms.level before3.t (.Param n)
        Result.ok (t, e, recps, level)
      else Result.ok (before3.t, before3.env, rp0, 0#u32)) = Result.ok (t7, e7, rps, elim) := by
    split at step
    · rename_i h
      obtain ⟨⟨n, e⟩, fresh, step⟩ := bind_eq_ok step
      obtain ⟨ps', ins, step⟩ := bind_eq_ok step
      obtain ⟨⟨level, t'⟩, lvl, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      refine ⟨t', e, rfl, ?_⟩
      rw [ite_eq_left h, fresh, bind_ok]
      change Aeneas.Std.bind (alloc.vec.Vec.insert rp0 0#usize n) (fun ps' =>
        Aeneas.Std.bind (term.Terms.level before3.t (.Param n)) (fun lt =>
          Result.ok (lt.2, e, ps', lt.1))) = _
      rw [ins, bind_ok, lvl, bind_ok]
    · rename_i h
      cases Result.ok_injective step
      exact ⟨_, _, rfl, by rw [ite_eq_right h]⟩
  obtain ⟨ctx3, capEq3, run⟩ := bind_eq_ok run
  obtain ⟨⟨store3, take3⟩, sel3, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms3, empty3⟩, termsEq3, run⟩ := bind_eq_ok run
  have termsSame3 := take_terms termsEq3
  subst terms3
  obtain ⟨vp3, clone3, run⟩ := bind_eq_ok run
  clear * - reply inp out checks checksOut inds ctors names decls recursive result indexLevels run table collectEq i at0 ps clone0 levels t paramsEq ctx1 store1 take1 capEq1 sel1 clone1 ck1 open1 end1 params formers ls lsEq1 local1 localEq1 bs1 bsEq1 t2 checks1 partsEq1 rec recursiveEq projsEq kEq leEq saved evSaved saveEq savedWritten writtenEq tempInp axiomsEq hrAx ctx2 capEq2 store2 take2 sel2 clone2 ck2 open2 end2 ctorsEq t4 checks2 partsEq2 etaEq restored restoreEq truncated truncEq inp1 refreshEq checks3 resetEq shapes res ils before2 declare2 before3 declare3 rp0 cloneRps t7 e7 rps elim branch ctx3 store3 take3 capEq3 sel3 vp3 clone3

finish_proof generate_inner_calls_reply_parts := by
  rw [vec_clone_ok (fun _ => rfl) rps] at clone3
  cases Result.ok_injective clone3
  rw [vec_clone_ok (fun _ => rfl) ps] at clone1 clone2 cloneRps
  cases Result.ok_injective clone1
  cases Result.ok_injective clone2
  cases Result.ok_injective cloneRps
  rw [vec_clone_ok (fun _ => rfl) i.d.params] at clone0
  rw [vec_clone_ok (fun _ => rfl) end1.en.local_binders] at bsEq1
  obtain ⟨ck3, open3, run⟩ := bind_eq_ok run
  obtain ⟨⟨r4, end3⟩, recs, run⟩ := bind_eq_ok run
  obtain ⟨⟨t9, checks4⟩, partsEq4, run⟩ := bind_eq_ok run
  obtain ⟨r4m, mapR4, run⟩ := bind_eq_ok run
  obtain ⟨ds, rfl⟩ : ∃ ds, r4m = .Ok ds := by
    cases r4m with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok ds => exact ⟨ds, rfl⟩
  have hr4 : r4 = .Ok ds := map_err_ok_eq_reply mapR4
  rw [hr4] at recs
  obtain ⟨depCtx, depCapture, run⟩ := bind_eq_ok run
  obtain ⟨known, key, run⟩ := bind_eq_ok run
  obtain ⟨dep, deps, run⟩ := bind_eq_ok run
  obtain ⟨depm, mapDep, run⟩ := bind_eq_ok run
  obtain ⟨uDep, rfl⟩ : ∃ uDep, depm = .Ok uDep := by
    cases depm with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok uDep => exact ⟨uDep, rfl⟩
  cases uDep
  have hdep : dep = .Ok () := map_err_ok_eq_reply mapDep
  rw [hdep] at deps
  obtain ⟨without, withoutEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨d, declared⟩, declareD, run⟩ := bind_eq_ok run
  obtain ⟨dm, mapDecl, run⟩ := bind_eq_ok run
  cases dm with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok uDecl =>
  cases uDecl
  have hd : d = .Ok () := map_err_ok_eq_reply mapDecl
  rw [hd] at declareD
  obtain ⟨⟨cr, checked, rulesChecks⟩, checkD, run⟩ := bind_eq_ok run
  obtain ⟨crm, mapCr, run⟩ := bind_eq_ok run
  cases crm with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok uCr =>
  cases uCr
  have hcr : cr = .Ok () := map_err_ok_eq_reply mapCr
  rw [hcr] at checkD
  obtain ⟨⟨last, finalChecks⟩, install, run⟩ := bind_eq_ok run
  obtain ⟨ret, tail⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj tail
  have fields := core.result.Result.Ok.inj ret
  simp only [Prod.mk.injEq] at fields
  obtain ⟨rfl, rfl, rfl, rfl⟩ := fields
  have namesEq := collected_former_names collectEq
  exact ⟨t, i, ps, levels, params, local1, bs1, table, shapes, rps, elim,
    ⟨ctx1, store1, take1, capEq1, sel1⟩, ck1, end1, t2, checks1,
    saved, evSaved, savedWritten, tempInp,
    ⟨ctx2, store2, take2, capEq2, sel2⟩,
    ck2, end2, t4, checks2, restored, truncated, inp1, checks3, before2, before3, t7, e7,
    ⟨ctx3, store3, take3, capEq3, sel3⟩,
    ck3, end3, t9, checks4, depCtx, known, without, declared, checked, rulesChecks,
    at0, (Result.ok_injective clone0).symm, namesEq,
    saved_locals_eq lsEq1 localEq1, (Result.ok_injective bsEq1).symm,
    paramsEq, open1, formers, partsEq1, recursiveEq, projsEq, kEq, leEq,
    saveEq, writtenEq, hrAx ▸ axiomsEq, open2, ctorsEq, partsEq2, etaEq,
    restoreEq, truncEq, refreshEq, resetEq, declare2, declare3, branch, open3, recs, partsEq4,
    depCapture, key, deps, withoutEq, declareD, checkD, install⟩

/-- Call-decomposition of `generateInnerReply reply` matching `Layered.Check.generate_inner_calls`,
with `saveDeclsReply inp.env reply = Result.ok (saved, evSaved)` in place of `env.Environment.save_decls`. -/
theorem generate_inner_calls_reply {cfg : limits.Config} {reply : DeclMapReply}
    {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names decls recursive result indexLevels}
    (run : generateInnerReply reply inp cfg checks inds ctors names =
      Result.ok (.Ok (decls, recursive, result, indexLevels), out, checksOut)) :
    ∃ t i ps levels formerParams local1 binders1 formCtorNames shapes recPs elim,
      ∃ p1 : PackageCapture { inp with t } checks, ∃ ck1 end1 t2 checks1,
      ∃ saved evSaved savedWritten tempInp,
      ∃ p2 : PackageCapture tempInp checks1,
      ∃ ck2 end2 t4 checks2 restored truncated inp1 checks3 before2 before3 t7 e7,
      ∃ p3 : PackageCapture { before3 with t := t7, env := e7 } checks3,
      ∃ ck3 end3 t9 checks4 depCtx known without declared checked rulesChecks,
      Slice.index_usize inds 0#usize = Result.ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = Result.ok (levels, t) ∧
      check.Checker.with_safety cfg t inp.env p1.ctx p1.selected ps i.d.unsafe_ = Result.ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), end1, formerParams) ∧
      check.Checker.into_parts end1 = Result.ok (t2, checks1) ∧
      inductive.has_recursive_ctor t2 inp.env ctors (alloc.vec.Vec.deref formCtorNames) = Result.ok recursive ∧
      inductive.init_projs_eta inds recursive = Result.ok (.Ok ()) ∧
      inductive.init_k_target t2 inds ctors result = Result.ok (.Ok ()) ∧
      inductive.check_large_elim t2 inds result = Result.ok (.Ok ()) ∧
      saveDeclsReply inp.env reply = Result.ok (saved, evSaved) ∧
      env.Environment.written_len evSaved = Result.ok savedWritten ∧
      inductive.declare_inductive_formers_as_axioms
        { inp with t := t2, env := evSaved, transaction_failed := true } inds = Result.ok (.Ok (), tempInp) ∧
      check.Checker.continuing cfg tempInp.t tempInp.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 =
        Result.ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result i.is_impredicative .Positive = Result.ok (.Ok shapes, end2) ∧
      check.Checker.into_parts end2 = Result.ok (t4, checks2) ∧
      inductive.check_eta_certified_shape inds (alloc.vec.Vec.deref shapes) = Result.ok (.Ok ()) ∧
      env.Environment.restore_decls tempInp.env saved = Result.ok restored ∧
      env.Environment.truncate_writes restored savedWritten = Result.ok truncated ∧
      parse.views.Input.refresh_context
        { tempInp with t := t4, transaction_failed := inp.transaction_failed, env := truncated } false =
        Result.ok inp1 ∧
      nbe.Store.reset_keeping_verdicts checks2 = Result.ok checks3 ∧
      inductive.declare_checked_inductives inp1 inds ctors (alloc.vec.Vec.deref formCtorNames)
        recursive result (alloc.vec.Vec.deref indexLevels) = Result.ok (.Ok (), before2) ∧
      inductive.declare_constructors before2 ctors i.params = Result.ok (.Ok (), before3) ∧
      (if i.has_large_elim then do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)
        else Result.ok (before3.t, before3.env, ps, 0#u32)) = Result.ok (t7, e7, recPs, elim) ∧
      check.Checker.with_safety cfg t7 e7 p3.ctx p3.selected recPs i.d.unsafe_ = Result.ok ck3 ∧
      inductive.recursor_declarations ck3 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) i.is_k i.has_large_elim elim =
        Result.ok (.Ok decls, end3) ∧
      check.Checker.into_parts end3 = Result.ok (t9, checks4) ∧
      parse.views.Input.context { before3 with t := t9, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := t9, env := e7 } known inds ctors (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := t9, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared cfg checks4 (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut) := by
  exact generate_inner_calls_reply_parts run

end Layered.Stateful
