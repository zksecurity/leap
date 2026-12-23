import Layered.Check.VerdictProvenance
import LeapRefinement.Host.Accessors
import LeapRefinement.Transfer.Twin.Synthetic

/-! Returning verifier subruns for native authorization and recording. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Leap.Refinement.Terms Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Leap.Host.Transfer

private theorem known_lookup_src {ev : env.Environment} {nm : Str}
    {out : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm).eval
      (Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm).entry q =
        Result.ok (out, rest)) :
    synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm = Result.ok out := by
  rw [Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_body] at run
  rw [synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_def]
  obtain ⟨m, get, run⟩ := body_bind_lift_ok run
  have eq : m = ev.name_map := (Result.ok_injective get).symm
  subst m
  rw [get, bind_ok]
  obtain ⟨_, _, lookup, run⟩ := body_bind_ok run
  rw [Leap.Host.Accessors.mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
    (m := ev.name_map) flat legal lookup, bind_ok]
  exact (body_lift_ok run).1

private theorem synthetic_known_resolved_src {ev : env.Environment}
    {out : nbe.Known} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Known.resolved.i4227437266.LeapRefinement.Host.Twin.Bodies.L003_7 ev).eval
      (Twin.Body.Kernel.nbe.Known.resolved.i4227437266.LeapRefinement.Host.Twin.Bodies.L003_7 ev).entry q =
        Result.ok (out, rest)) :
    nbe.Known.resolved synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32 ev =
      Result.ok out := by
  rw [Twin.Body.Kernel.nbe.Known.resolved.i4227437266.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  rw [nbe.Known.resolved.eq_def]
  dsimp only [synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32]
  iterate 20
    obtain ⟨_, _, lookup, run⟩ := body_bind_ok run
    rw [known_lookup_src flat legal lookup, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ lookup
    replace legal := allReplies_suffix (pre ▸ legal)
  exact (body_lift_ok run).1

private theorem synthetic_known_src {ev : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Known} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.synthetic.known ev ctx).eval
      (Twin.Body.Kernel.synthetic.known ev ctx).entry q = Result.ok (out, rest)) :
    synthetic.known ev ctx = Result.ok out := by
  rw [Twin.Body.Kernel.synthetic.known.eq_body] at run
  rw [synthetic.known.eq_def]
  by_cases live : ctx.live = true
  · rw [ite_eq_left live]
    exact synthetic_known_resolved_src flat legal ((body_dite_pos live).symm.trans run)
  · rw [ite_eq_right live]
    exact (body_lift_ok ((body_dite_neg live).symm.trans run)).1

theorem nbe.Known.new_src {ev : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Known} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Known.new ev ctx).eval
      (Twin.Body.Kernel.nbe.Known.new ev ctx).entry q = Result.ok (out, rest)) :
    nbe.Known.new ev ctx = Result.ok out := by
  rw [Twin.Body.Kernel.nbe.Known.new.eq_body] at run
  exact synthetic_known_src flat legal run

end Leap.Host.Transfer

namespace Layered.Check

private abbrev VerifierIn := Twin.Body.Kernel.native.authorized.In
private abbrev VerifierOut := Twin.Body.Kernel.native.authorized.Out

private abbrev VerifyRow (ev : env.Environment) (n : U32) : Prop :=
  ∃ d : env.Decl, lookupDeclInMap ev.decls n = .ok (some d) ∧ d.params.val = [] ∧ declSafe d

private def verifierRowSpec (owner : Option InputId) : ∀ i, VerifierIn i →
    Cursor pureSignature → VerifierOut i → Cursor pureSignature → Prop
  | ⟨1, _⟩, input, q, out, _ =>
    AllReplies (LegalReply pureClosures owner) q →
    (∀ fm, (alloc.sync.Arc.deref input.2.1.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    out.1 = true → VerifyRow input.2.1 input.2.2.2.2
  | _, _, _, _, _ => True

private theorem verifierRow_verify (owner : Option InputId) (input : VerifierIn 1) :
    MBodySpec (verifierRowSpec owner) (verifierRowSpec owner 1 input)
      (Twin.Body.Kernel.native.verify.member input) := by
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at input
  rcases input with ⟨t, ev, ctx, vs, n⟩
  intro calls _ q out rest run legal flat yes
  change VerifyRow ev n
  unfold Twin.Body.Kernel.native.verify.member at run
  dsimp only at run
  have _refuse {t₀ : term.Terms} {vs₀ : NativeVerdicts} {q₀ : Cursor pureSignature}
      (bad : (MBody.lift (Result.ok (false, t₀, vs₀))).evalWith calls (MBody.lift (Result.ok (false, t₀, vs₀))).entry q₀ = .ok (out, rest)) : False := by
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
    have impossible := congrArg Prod.fst (Result.ok_injective eq)
    exact Bool.false_ne_true (impossible.trans yes)
  obtain ⟨spell, afterName, nameRun, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ (MBody.evalWith_ofBody_ok nameRun)
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨text, _, run⟩ := bind_lift_ok run
  obtain ⟨op, _, run⟩ := bind_lift_ok run
  obtain ⟨map, selected, run⟩ := bind_lift_ok run
  have same : map = alloc.sync.Arc.deref ev.decls := by
    simpa [env.Environment.impl.decls] using (Result.ok_injective selected).symm
  subst map
  obtain ⟨row, _, read, _rowRun⟩ := bind_body_ok run
  have _found := Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl flat legal read

  have run := _rowRun
  cases row with
  | none => exact (_refuse run).elim
  | some row =>
    obtain ⟨_, deref, run⟩ := bind_lift_ok run
    obtain rfl := Result.ok_injective deref
    obtain ⟨empty, args, run⟩ := bind_lift_ok run
    by_cases noParams : empty = true
    · replace run := (evalWith_dite_pos noParams).symm.trans run
      obtain ⟨_, deref, run⟩ := bind_lift_ok run
      obtain rfl := Result.ok_injective deref
      by_cases isUnsafe : (alloc.sync.Arc.deref row).unsafe_ = true
      · exact (_refuse ((evalWith_dite_pos isUnsafe).symm.trans run)).elim
      · replace run := (evalWith_dite_neg isUnsafe).symm.trans run
        obtain ⟨_, deref, run⟩ := bind_lift_ok run
        obtain rfl := Result.ok_injective deref
        by_cases isPartial : (alloc.sync.Arc.deref row).partial = true
        · exact (_refuse ((evalWith_dite_pos isPartial).symm.trans run)).elim
        · subst empty
          refine ⟨row, _found, ?_, Bool.eq_false_iff.mpr isUnsafe, Bool.eq_false_iff.mpr isPartial⟩
          change Result.ok (alloc.sync.Arc.deref row).params.val.isEmpty = Result.ok true at args
          simpa [alloc.sync.Arc.deref] using Result.ok_injective args
    · exact (_refuse ((evalWith_dite_neg noParams).symm.trans run)).elim

private theorem verifierRow_member (owner : Option InputId) :
    ∀ i x, MBodySpec (verifierRowSpec owner) (verifierRowSpec owner i x)
      (Twin.Body.Kernel.native.authorized.members i x)
  | ⟨0, _⟩, _ => fun _ _ _ _ _ _ => True.intro
  | ⟨1, _⟩, input => verifierRow_verify owner input
  | ⟨2, _⟩, _ => fun _ _ _ _ _ _ => True.intro
  | ⟨i + 3, h⟩, _ => absurd h (by omega)

theorem NativeVerifierRun.queryRow {t out : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {vs after : NativeVerdicts} {n : U32}
    {owner : Option InputId} {used : Cursor pureSignature} {rows : U32 → Option env.Decl}
    (envOK : EnvOK t ev ctx rows) (receipt : NativeVerifierRun t ev ctx vs n out after owner used) :
    ∃ d : env.Decl, lookupDeclInMap ev.decls n = .ok (some d) ∧ d.params.val = [] ∧ declSafe d := by
  have run := receipt.returns
  dsimp only at run
  rw [Twin.Body.Kernel.native.verify.eq_body] at run
  have row := Body.mutual_spec (spec := verifierRowSpec owner) _ (verifierRow_member owner)
    1 (t, ev, ctx, vs, n) used (true, out, after) List.nil run
  exact row receipt.legal envOK.declsFlat rfl

private noncomputable abbrev verdictLookup (vs : NativeVerdicts) (n : U32) : Result (Option Bool) :=
  std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 vs n

private noncomputable abbrev verdictInsert (vs : NativeVerdicts) (n : U32) (yes : Bool) :
    Result (Option Bool × NativeVerdicts) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher vs n yes

private def authorizationSpec : ∀ i, VerifierIn i → Cursor pureSignature →
    VerifierOut i → Cursor pureSignature → Prop
  | ⟨0, _⟩, p, q, out, rest =>
    (verdictLookup p.2.2.2.1 p.2.2.2.2 = .ok (some out.1) ∧ out.2.1 = p.1 ∧
      out.2.2 = p.2.2.2.1 ∧ rest = q) ∨
    (verdictLookup p.2.2.2.1 p.2.2.2.2 = .ok none ∧
      ∃ vs' previous,
        let body := Twin.Body.Kernel.native.verify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        body.eval body.entry q = .ok ((out.1, out.2.1, vs'), rest) ∧
          verdictInsert vs' p.2.2.2.2 out.1 = .ok (previous, out.2.2))
  | _, _, _, _, _ => True

private theorem authorization_member :
    ∀ i x, MBodySpec (fun j a q w mid =>
      let body := Body.mutual Twin.Body.Kernel.native.authorized.members j a
      body.eval body.entry q = .ok (w, mid) ∧ authorizationSpec j a q w mid)
      (authorizationSpec i x) (Twin.Body.Kernel.native.authorized.members i x)
  | ⟨0, _⟩, input => by
    change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at input
    rcases input with ⟨t, ev, ctx, vs, n⟩
    intro calls ih q out rest run
    change (Twin.Body.Kernel.native.authorized.member (t, ev, ctx, vs, n)).evalWith calls _ q =
      .ok (out, rest) at run
    unfold Twin.Body.Kernel.native.authorized.member at run
    dsimp only at run
    obtain ⟨cached, found, run⟩ := bind_lift_ok run
    cases cached with
    | some yes =>
      obtain ⟨returned, same⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective returned
      exact .inl ⟨found, rfl, rfl, same⟩
    | none =>
      dsimp only at run
      obtain ⟨⟨yes, t', vs'⟩, mid, checked, insert⟩ := MBody.evalWith_bind_ok run
      have actual := (ih (1 : Fin 3) (t, ev, ctx, vs, n) q (yes, t', vs') mid
        (MBody.evalWith_call_ok checked)).1
      obtain ⟨insertResult, sameRest⟩ := MBody.evalWith_lift_ok insert
      obtain ⟨⟨previous, after⟩, updated, done⟩ := bind_eq_ok insertResult
      cases Result.ok_injective done
      exact .inr ⟨found, vs', previous, sameRest.symm ▸ actual, updated⟩
  | ⟨1, _⟩, _ => fun _ _ _ _ _ _ => True.intro
  | ⟨2, _⟩, _ => fun _ _ _ _ _ _ => True.intro
  | ⟨i + 3, h⟩, _ => absurd h (by omega)

theorem nativeAuthorized_callsP {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {yes : Bool} {q rest : Cursor pureSignature}
    (run : let body := Twin.Body.Kernel.native.authorized t ev ctx vs n
      body.eval body.entry q = .ok ((yes, t', after), rest)) :
    (verdictLookup vs n = .ok (some yes) ∧ t' = t ∧ after = vs ∧ rest = q) ∨
    (verdictLookup vs n = .ok none ∧
      ∃ vs' previous,
        let body := Twin.Body.Kernel.native.verify t ev ctx vs n
        body.eval body.entry q = .ok ((yes, t', vs'), rest) ∧
          verdictInsert vs' n yes = .ok (previous, after)) := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.authorized.eq_body] at run
  exact Body.mutual_spec_of_runs (spec := authorizationSpec) _ authorization_member
    0 (t, ev, ctx, vs, n) q (yes, t', after) rest run

private abbrev KnownFlat (ev : env.Environment) : Prop :=
  ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev VerifyLoopResult :=
  (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)

/-- The non-arithmetic arms of the native verifier are selected by these three spellings. -/
def LiteralVerifierName (text : Str) : Prop :=
  text = toStr "String.ofList" ∨ text = toStr "ByteArray.size" ∨ text = toStr "ByteArray.getAsNat!"

/-- The selected literal verifier first accepts a canonical package at the cursor
immediately following resolution of the known names. -/
def LiteralVerifierPackage (t : term.Terms) (ev : env.Environment) (k : nbe.Known)
    (q : Cursor pureSignature) : Prop :=
  ∃ rest, (let body := Twin.Body.Kernel.nbe.canonical_string_package t ev k
           body.eval body.entry q = .ok (true, rest)) ∨
          (let body := Twin.Body.Kernel.nbe.canonical_byte_array_package t ev k
           body.eval body.entry q = .ok (true, rest))

private theorem accepted_name {a b : Str}
    (h : Str.Insts.CoreCmpPartialEqStr.eq a b = .ok true) : a = b := by
  simpa [Str.Insts.CoreCmpPartialEqStr.eq] using h

/-- The selected package, dependency slice and closure run belong to the same spelling.
The string closure starts with both the submitted name and the resolved character conversion. -/
def LiteralVerifierSelection (t : term.Terms) (ev : env.Environment) (k : nbe.Known)
    (n : U32) (text : Str) (closure : Option native.Closure) (deps : Slice native.Op)
    (q rest : Cursor pureSignature) : Prop :=
  (text = toStr "String.ofList" ∧ k.string_of_list = some n ∧
    ∃ char mid, ∃ roots : alloc.vec.Vec U32, k.char_of_nat = some char ∧
      (let body := Twin.Body.Kernel.nbe.canonical_string_package t ev k
       body.eval body.entry q = .ok (true, mid)) ∧ roots.val = [n, char] ∧
      (let body := Twin.Body.Kernel.native.Closure.roots t ev roots
       body.eval body.entry mid = .ok (closure, rest)) ∧ deps.val = [.Ble, .Add, .Div, .Mod]) ∨
  (text = toStr "ByteArray.size" ∧
    (let body := Twin.Body.Kernel.nbe.canonical_byte_array_package t ev k
     body.eval body.entry q = .ok (true, rest)) ∧
    ∃ c, closure = some c ∧ native.Closure.Insts.CoreDefaultDefault.default = .ok c ∧ deps.val = []) ∨
  (text = toStr "ByteArray.getAsNat!" ∧
    ∃ ofNat mid, k.uint8_of_nat = some ofNat ∧
      (let body := Twin.Body.Kernel.nbe.canonical_byte_array_package t ev k
       body.eval body.entry q = .ok (true, mid)) ∧
      (let body := Twin.Body.Kernel.native.Closure.of t ev ofNat
       body.eval body.entry mid = .ok (closure, rest)) ∧ deps.val = [.Mod])

theorem LiteralVerifierSelection.spelling {t ev k n text closure deps q rest}
    (h : LiteralVerifierSelection t ev k n text closure deps q rest) : LiteralVerifierName text := by
  rcases h with h | h | h
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr h.1)

theorem LiteralVerifierSelection.package {t ev k n text closure deps q rest}
    (h : LiteralVerifierSelection t ev k n text closure deps q rest) : LiteralVerifierPackage t ev k q := by
  rcases h with ⟨_, _, _, mid, _, _, run, _⟩ | ⟨_, run, _⟩ | ⟨_, _, mid, _, run, _⟩
  · exact ⟨mid, .inl run⟩
  · exact ⟨rest, .inr run⟩
  · exact ⟨mid, .inr run⟩

private theorem accepted_slot {slot : Option U32} {n : U32}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 slot (some n) = .ok true) :
    slot = some n := by
  cases slot <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
    core.cmp.impls.PartialEqU32.eq] at h ⊢
  exact h

/-- Early refusals preserve the input. All other results come from one dependency loop. -/
theorem nativeVerify_entry {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {vs : NativeVerdicts} {n : U32}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {result : Bool × term.Terms × NativeVerdicts}
    {calls : ∀ i, VerifierIn i → Core pureSignature (VerifierOut i)}
    (callPrefix : ∀ i x q w mid, calls i x q = .ok (w, mid) → ∃ u, q = u ++ mid)
    (_legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.native.verify.member (t, ev, ctx, vs, n)).evalWith calls
      (Twin.Body.Kernel.native.verify.member (t, ev, ctx, vs, n)).entry q = .ok (result, rest)) :
    result = (false, t, vs) ∨
    ∃ spelling text op known closure deps afterName afterRow afterKnown beforeLoop,
      (let body := Twin.Body.Kernel.native.spelling ev n
       body.eval body.entry q = .ok (spelling, afterName)) ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref spelling = .ok text ∧
      native.Op.of text = .ok op ∧
      AllReplies (LegalReply pureClosures owner) afterRow ∧
      (let body := Twin.Body.Kernel.nbe.Known.new ev ctx
       body.eval body.entry afterRow = .ok (known, afterKnown)) ∧
      AllReplies (LegalReply pureClosures owner) afterKnown ∧
      (match (generalizing := false) op with
       | some arith =>
         (let body := Twin.Body.Kernel.native.Closure.of t ev n
          body.eval body.entry afterKnown = .ok (some closure, beforeLoop)) ∧
         arith.dependencies = .ok deps
       | none => LiteralVerifierSelection t ev known n text (some closure) deps afterKnown beforeLoop) ∧
      AllReplies (LegalReply pureClosures owner) beforeLoop ∧
      ∃ loop : VerifyLoopResult,
        calls (2 : Fin 3) (t, ev, ctx, vs, n, spelling, op, known, deps, closure, 0#usize) beforeLoop =
          .ok (loop, rest) ∧
        result = (match loop with | .inl (t', vs') => (false, t', vs') | .inr answer => answer) := by
  unfold Twin.Body.Kernel.native.verify.member at run
  dsimp only at run
  have _early {cursor : Cursor pureSignature}
      (bad : (MBody.lift (Result.ok (false, t, vs))).evalWith calls
        (MBody.lift (Result.ok (false, t, vs))).entry cursor = .ok (result, rest)) :
      result = (false, t, vs) :=
    (Result.ok_injective (MBody.evalWith_lift_ok bad).1).symm
  by_cases unchanged : result = (false, t, vs)
  · exact .inl unchanged
  right
  obtain ⟨spelling, afterName, nameRun, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ nameRun
  have _legal := allReplies_suffix (cut ▸ _legal)
  obtain ⟨text, _deref, run⟩ := bind_lift_ok run
  obtain ⟨op, _recognized, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨row, afterRow, read, _rowRun⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have _legal := allReplies_suffix (cut ▸ _legal)

  have run := _rowRun
  obtain _ | row := row
  · exact (unchanged (_early run)).elim
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨empty, _, run⟩ := bind_lift_ok run
  by_cases params : empty = true
  case neg => exact (unchanged (_early ((evalWith_dite_neg params).symm.trans run))).elim
  replace run := (evalWith_dite_pos params).symm.trans run
  obtain ⟨d, _, run⟩ := bind_lift_ok run
  by_cases isUnsafe : d.unsafe_ = true
  · exact (unchanged (_early ((evalWith_dite_pos isUnsafe).symm.trans run))).elim
  replace run := (evalWith_dite_neg isUnsafe).symm.trans run
  obtain ⟨d, _, run⟩ := bind_lift_ok run
  by_cases isPartial : d.partial = true
  · exact (unchanged (_early ((evalWith_dite_pos isPartial).symm.trans run))).elim
  replace run := (evalWith_dite_neg isPartial).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨isDefinition, _, run⟩ := bind_lift_ok run
  by_cases definition : isDefinition = true
  case neg => exact (unchanged (_early ((evalWith_dite_neg definition).symm.trans run))).elim
  have _defRun := (evalWith_dite_pos definition).symm.trans run

  obtain ⟨known, afterKnown, knownRun, run⟩ := bind_body_ok _defRun
  obtain ⟨_, cut⟩ := body_prefix _ _ knownRun
  have legalKnown := allReplies_suffix (cut ▸ _legal)
  obtain ⟨selection, beforeLoop, selected, run⟩ := MBody.evalWith_bind_ok run
  have legalBefore : AllReplies (LegalReply pureClosures owner) beforeLoop := by
    obtain ⟨_, cut⟩ := member_prefix callPrefix _ _ selected
    exact allReplies_suffix (cut ▸ legalKnown)
  suffices chosen : (match (generalizing := false) selection with
    | .inr answer => answer = (false, t, vs)
    | .inl (selectedOp, slots, closure, deps) =>
      selectedOp = op ∧ slots = known ∧
      match (generalizing := false) op with
      | some arith =>
        (let body := Twin.Body.Kernel.native.Closure.of t ev n
         body.eval body.entry afterKnown = .ok (closure, beforeLoop)) ∧
        arith.dependencies = .ok deps
      | none => LiteralVerifierSelection t ev known n text closure deps afterKnown beforeLoop) by
    rcases selection with ⟨chosenOp, slots, closure, deps⟩ | answer
    · obtain ⟨rfl, rfl, info⟩ := chosen
      cases closure with
      | none => exact (unchanged (_early run)).elim
      | some closure =>
        obtain ⟨loop, _, loopRun, finish⟩ := MBody.evalWith_bind_ok run
        obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
        refine ⟨spelling, text, _, _, closure, deps, afterName, afterRow, afterKnown, beforeLoop,
          nameRun, _deref, _recognized, _legal, knownRun, legalKnown, info, legalBefore, loop,
          MBody.evalWith_call_ok loopRun, ?_⟩
        rcases loop with ⟨t', vs'⟩ | verdict <;> exact (Result.ok_injective done).symm
    · have done := Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact (unchanged (done.symm.trans chosen)).elim

  cases op
  case some arith =>
    obtain ⟨cl, mid, closed, selected⟩ := bind_body_ok selected
    obtain ⟨lifted, rfl⟩ := MBody.evalWith_lift_ok selected
    obtain ⟨deps, dependencies, answer⟩ := bind_eq_ok lifted
    cases Result.ok_injective answer
    exact ⟨rfl, rfl, closed, dependencies⟩
  obtain ⟨s, asStr, selected⟩ := bind_lift_ok selected
  have eq : s = text := Result.ok_injective (asStr.symm.trans _deref)
  subst s
  obtain ⟨isString, _strEq, selected⟩ := bind_lift_ok selected
  obtain ⟨choice, afterChoice, arm, finish⟩ := MBody.evalWith_bind_ok selected
  suffices (match (generalizing := false) choice with
    | .inr answer => answer = (false, t, vs)
    | .inl (slots, cl, ds) => slots = known ∧ LiteralVerifierSelection t ev known n text cl ds afterKnown afterChoice) by
    rcases choice with ⟨slots, cl, ds⟩ | answer <;>
      (obtain ⟨ans, rfl⟩ := MBody.evalWith_lift_ok finish; cases Result.ok_injective ans)
    · exact ⟨rfl, this⟩
    · exact this

  by_cases str : isString = true
  · subst isString
    replace arm := (evalWith_dite_pos (rfl : true = true)).symm.trans arm
    obtain ⟨same, sameEq, arm⟩ := bind_lift_ok arm
    by_cases sameName : same = true
    · replace arm := (evalWith_dite_pos sameName).symm.trans arm
      obtain ⟨packageOK, afterPackage, packageRun, arm⟩ := bind_body_ok arm
      by_cases good : packageOK = true
      · replace arm := (evalWith_dite_pos good).symm.trans arm
        cases h : known.char_of_nat with
        | none => rw [h] at arm; cases Result.ok_injective (MBody.evalWith_lift_ok arm).1; rfl
        | some char =>
          rw [h] at arm
          obtain ⟨roots, rootsEq, arm⟩ := bind_lift_ok arm
          obtain ⟨_, _, closed, arm⟩ := bind_body_ok arm
          obtain ⟨branch, rfl⟩ := MBody.evalWith_lift_ok arm
          obtain ⟨_, depsEq, returned⟩ := bind_eq_ok branch
          cases Result.ok_injective returned
          refine ⟨rfl, .inl ⟨accepted_name _strEq, accepted_slot (sameName ▸ sameEq),
            char, afterPackage, alloc.slice.Slice.into_vec roots, h, good ▸ packageRun, ?_, closed, ?_⟩⟩
          · cases Result.ok_injective rootsEq
            rfl
          · cases Result.ok_injective depsEq
            rfl
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg good).symm.trans arm)).1; rfl
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg sameName).symm.trans arm)).1; rfl
  · replace arm := (evalWith_dite_neg str).symm.trans arm
    obtain ⟨size, sizeEq, arm⟩ := bind_lift_ok arm
    by_cases isSize : size = true
    · replace arm := (evalWith_dite_pos isSize).symm.trans arm
      obtain ⟨packageOK, afterPackage, packageRun, arm⟩ := bind_body_ok arm
      obtain ⟨branch, rfl⟩ := MBody.evalWith_lift_ok arm
      split at branch
      · rename_i good
        obtain ⟨_, defaultEq, returned⟩ := bind_eq_ok branch
        obtain ⟨_, depsEq, returned⟩ := bind_eq_ok returned
        cases Result.ok_injective returned
        refine ⟨rfl, .inr (.inl ⟨accepted_name (isSize ▸ sizeEq), good ▸ packageRun,
          _, rfl, defaultEq, ?_⟩)⟩
        cases Result.ok_injective depsEq
        rfl
      · cases Result.ok_injective branch; rfl
    · replace arm := (evalWith_dite_neg isSize).symm.trans arm
      obtain ⟨get, getEq, arm⟩ := bind_lift_ok arm
      by_cases isGet : get = true
      · replace arm := (evalWith_dite_pos isGet).symm.trans arm
        obtain ⟨packageOK, afterPackage, packageRun, arm⟩ := bind_body_ok arm
        by_cases good : packageOK = true
        · replace arm := (evalWith_dite_pos good).symm.trans arm
          cases h : known.uint8_of_nat with
          | none => rw [h] at arm; cases Result.ok_injective (MBody.evalWith_lift_ok arm).1; rfl
          | some ofNat =>
            rw [h] at arm
            obtain ⟨_, _, closed, arm⟩ := bind_body_ok arm
            obtain ⟨branch, rfl⟩ := MBody.evalWith_lift_ok arm
            obtain ⟨_, depsEq, returned⟩ := bind_eq_ok branch
            cases Result.ok_injective returned
            refine ⟨rfl, .inr (.inr ⟨accepted_name (isGet ▸ getEq), ofNat, afterPackage,
              h, good ▸ packageRun, closed, ?_⟩)⟩
            cases Result.ok_injective depsEq
            rfl
        · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg good).symm.trans arm)).1; rfl
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isGet).symm.trans arm)).1; rfl

/-- A positive verification reaches a dependency loop using the known slots resolved at entry.
Arithmetic operations use the checked declaration's closure and the operation's own dependencies. -/
theorem nativeVerify_dependencies_startP {t out : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {vs after : NativeVerdicts} {n : U32}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.verify t ev ctx vs n
      body.eval body.entry q = .ok ((true, out, after), rest)) :
    ∃ spelling text op known closure deps afterName afterRow afterKnown beforeLoop,
      (let body := Twin.Body.Kernel.native.spelling ev n
       body.eval body.entry q = .ok (spelling, afterName)) ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref spelling = .ok text ∧
      native.Op.of text = .ok op ∧
      AllReplies (LegalReply pureClosures owner) afterRow ∧
      (let body := Twin.Body.Kernel.nbe.Known.new ev ctx
       body.eval body.entry afterRow = .ok (known, afterKnown)) ∧
      AllReplies (LegalReply pureClosures owner) afterKnown ∧
      (match (generalizing := false) op with
       | some arith =>
         (let body := Twin.Body.Kernel.native.Closure.of t ev n
          body.eval body.entry afterKnown = .ok (some closure, beforeLoop)) ∧
         arith.dependencies = .ok deps
       | none => LiteralVerifierSelection t ev known n text (some closure) deps afterKnown beforeLoop) ∧
      AllReplies (LegalReply pureClosures owner) beforeLoop ∧
      (let body := Twin.Body.Kernel.native.verify_loop t ev ctx vs n spelling op known deps closure 0#usize
       body.eval body.entry beforeLoop = .ok (.inr (true, out, after), rest)) := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.verify.eq_body] at run
  obtain ⟨calls, actual, run⟩ := Body.mutual_local_run _ run
  change (Twin.Body.Kernel.native.verify.member (t, ev, ctx, vs, n)).evalWith calls _ q =
    .ok ((true, out, after), rest) at run
  rcases nativeVerify_entry (fun i x q w mid h => body_prefix _ _ (actual i x q w mid h)) legal run with
    refused | ⟨spelling, text, op, known, closure, deps, afterName, afterRow, afterKnown, beforeLoop,
      nameRun, deref, recognized, legalRow, knownRun, legalKnown, info, legalBefore, loop, call, done⟩
  · cases refused
  · rcases loop with ⟨t', vs'⟩ | verdict
    · cases done
    · cases done
      exact ⟨spelling, text, op, known, closure, deps, afterName, afterRow, afterKnown, beforeLoop,
        nameRun, deref, recognized, legalRow, knownRun, legalKnown, info, legalBefore,
        actual (2 : Fin 3) _ beforeLoop _ _ call⟩

private abbrev CallRun {α : Type} (body : Body pureSignature α)
    (q : Cursor pureSignature) (out : α) (rest : Cursor pureSignature) : Prop :=
  body.eval body.entry q = .ok (out, rest)

/-- Each named dependency authorizes the handle in its closure, at the preceding call's returned terms and verdicts. -/
inductive NativeDependencyRuns (ev : env.Environment) (ctx : synthetic.Context) (closure : native.Closure) :
    List native.Op → term.Terms → NativeVerdicts → Cursor pureSignature →
      term.Terms → NativeVerdicts → Cursor pureSignature → Prop where
  | nil {t vs q} : NativeDependencyRuns ev ctx closure List.nil t vs q t vs q
  | cons {dep deps t vs q t₁ vs₁ q₁ out after rest text d} :
      dep.spelling = .ok text → closure.get text = .ok (some d) →
      (let body := Twin.Body.Kernel.native.authorized t ev ctx vs d
       body.eval body.entry q = .ok ((true, t₁, vs₁), q₁)) →
      NativeDependencyRuns ev ctx closure deps t₁ vs₁ q₁ out after rest →
      NativeDependencyRuns ev ctx closure (dep :: deps) t vs q out after rest

theorem NativeDependencyRuns.legal {ev : env.Environment} {ctx : synthetic.Context} {closure : native.Closure}
    {deps : List native.Op} {t out : term.Terms} {vs after : NativeVerdicts}
    {q rest : Cursor pureSignature} {owner : Option InputId}
    (calls : NativeDependencyRuns ev ctx closure deps t vs q out after rest)
    (legal : AllReplies (LegalReply pureClosures owner) q) :
    AllReplies (LegalReply pureClosures owner) rest := by
  induction calls with
  | nil => exact legal
  | cons _ _ authorized _ ih =>
    obtain ⟨_, cut⟩ := body_prefix _ _ authorized
    exact ih (allReplies_suffix (cut ▸ legal))

/-- A positive dependency loop consists of its ordered authorization runs and the terminal verifier step. -/
theorem nativeVerifyLoop_dependenciesP {ev : env.Environment} {ctx : synthetic.Context} {n : U32}
    {spelling : String} {op : Option native.Op} {known : nbe.Known} {closure : native.Closure} {deps : Slice native.Op}
    {out : term.Terms} {after : NativeVerdicts} {rest : Cursor pureSignature}
    (i : Usize) (t : term.Terms) (vs : NativeVerdicts) (q : Cursor pureSignature)
    (run : let body := Twin.Body.Kernel.native.verify_loop t ev ctx vs n spelling op known deps closure i
      body.eval body.entry q = .ok (.inr (true, out, after), rest)) :
    ∃ j entry maps cursor, ¬ j < deps.len ∧
      NativeDependencyRuns ev ctx closure (deps.val.drop i.val) t vs q entry maps cursor ∧
      (let body := Twin.Body.Kernel.native.verify_loop entry ev ctx maps n spelling op known deps closure j
       body.eval body.entry cursor = .ok (.inr (true, out, after), rest)) := by
  by_cases more : i < deps.len
  · have localRun := run
    dsimp only at localRun
    rw [Twin.Body.Kernel.native.verify_loop.eq_body] at localRun
    obtain ⟨oracle, actual, localRun⟩ := Body.mutual_local_run _ localRun
    change (Twin.Body.Kernel.native.verify_loop.member (t, ev, ctx, vs, n, spelling, op, known, deps, closure, i)).evalWith
      oracle _ q = .ok (.inr (true, out, after), rest) at localRun
    unfold Twin.Body.Kernel.native.verify_loop.member at localRun
    dsimp only at localRun
    replace localRun := (evalWith_dite_pos more).symm.trans localRun
    obtain ⟨dep, indexed, localRun⟩ := bind_lift_ok localRun
    obtain ⟨text, depSpelling, localRun⟩ := bind_lift_ok localRun
    obtain ⟨target, lookup, localRun⟩ := bind_lift_ok localRun
    cases target with
    | none =>
      obtain ⟨refused, _⟩ := MBody.evalWith_lift_ok localRun
      cases Result.ok_injective refused
    | some target =>
      obtain ⟨⟨b, t₁, vs₁⟩, q₁, launched, localRun⟩ := MBody.evalWith_bind_ok localRun
      cases b with
      | false =>
        replace localRun := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans localRun
        obtain ⟨refused, _⟩ := MBody.evalWith_lift_ok localRun
        cases Result.ok_injective refused
      | true =>
        replace localRun := (evalWith_dite_pos (rfl : true = true)).symm.trans localRun
        have authorized := actual (0 : Fin 3) (t, ev, ctx, vs, target) q _ q₁
          (MBody.evalWith_call_ok launched)
        obtain ⟨next, advanced, again⟩ := bind_lift_ok localRun
        have continued := actual (2 : Fin 3) (t₁, ev, ctx, vs₁, n, spelling, op, known, deps, closure, next) q₁ _ rest
          (MBody.evalWith_call_ok again)
        obtain ⟨bound, depEq⟩ := slice_index_val indexed
        have advance : next.val = i.val + 1 := by
          have eq : i.wrapping_add 1#usize = next := Result.ok_injective advanced
          rw [← eq, usize_wrapping_succ_val i bound deps.property]
        obtain ⟨j, entry, maps, cursor, last, ordered, terminal⟩ :=
          nativeVerifyLoop_dependenciesP next t₁ vs₁ q₁ continued
        refine ⟨j, entry, maps, cursor, last, ?_, terminal⟩
        rw [List.drop_eq_getElem_cons bound, ← depEq]
        exact .cons depSpelling lookup authorized (by simpa only [advance] using ordered)
  · refine ⟨i, t, vs, q, more, ?_, run⟩
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt more)]
    exact .nil
termination_by deps.val.length - i.val
decreasing_by simp only [advance]; omega

/-- The arithmetic verifier, or the literal schema verifier selected by the spelling. -/
def VerifyDispatch (v : native.Verifier) (ev : env.Environment) (n : U32) (spelling : String)
    (op : Option native.Op) (known : nbe.Known) (closure : native.Closure)
    (q : Cursor pureSignature) (result : Option Unit × native.Verifier) (rest : Cursor pureSignature) : Prop :=
  match op with
  | some arith => CallRun (Twin.Body.Kernel.native.Verifier.op v arith n ev closure) q result rest
  | none =>
    let eq := alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq spelling
    (eq (toStr "String.ofList") = .ok true ∧
      CallRun (Twin.Body.Kernel.native.literals.Verifier.string_schemas v ev known closure) q result rest) ∨
    (eq (toStr "String.ofList") = .ok false ∧ ∃ size, eq (toStr "ByteArray.size") = .ok size ∧
      CallRun (Twin.Body.Kernel.native.literals.Verifier.byte_schemas v known n closure size) q result rest)

theorem VerifyDispatch.prefix {v ev n spelling op known closure q result rest}
    (dispatch : VerifyDispatch v ev n spelling op known closure q result rest) :
    ∃ u, q = u ++ rest := by
  cases op with
  | some arith => exact body_prefix _ _ dispatch
  | none =>
    rcases dispatch with ⟨_, call⟩ | ⟨_, _, _, call⟩ <;> exact body_prefix _ _ call

/-- After authorizing its dependencies, a returning verifier checks a schema and rewinds its terms. -/
def VerifyTailAny (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (n : U32) (spelling : String) (op : Option native.Op) (known : nbe.Known)
    (closure : native.Closure) (verdict : Option Unit) (out : term.Terms)
    (q rest : Cursor pureSignature) : Prop :=
  ∃ nat zero succ mark blank hb en one built boolean checked rewindTerms
    beforeEngine afterEngine afterOne afterBool afterOp,
    known.nat = some nat ∧ known.nat_zero = some zero ∧ known.nat_succ = some succ ∧
    t.checkpoint = .ok mark ∧ native.HEARTBEATS = .ok hb ∧
    CallRun Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default
      q blank beforeEngine ∧
    CallRun (Twin.Body.Kernel.nbe.Engine.without_native t ev { ctx with «opaque» := none } hb native.DEPTH)
      beforeEngine en afterEngine ∧
    CallRun (Twin.Body.Kernel.term.Terms.succ en.t 0#u32) afterEngine (one, built) afterOne ∧
    CallRun (Twin.Body.Kernel.native.boolean ev known) afterOne boolean afterBool ∧
    VerifyDispatch ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩
      ev n spelling op known closure afterBool (verdict, checked) afterOp ∧
    (let parts := checked.en.into_parts
     ∃ store, parts = .ok (rewindTerms, store)) ∧
    CallRun (Twin.Body.Kernel.term.Terms.rewind rewindTerms mark) afterOp out rest

#decompose Twin.Body.Kernel.native.verify_loop.member VerifyLoop.member_split
  argArg 3 (lam 1 (full)) => VerifyLoop.twinMore
  argArg 4 (lam 1 (full)) => VerifyLoop.twinDone


theorem native_verify_loop_done {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs : NativeVerdicts} {n : U32} {spelling : String} {op : Option native.Op}
    {known : nbe.Known} {closure : native.Closure} {deps : Slice native.Op} {i : Usize}
    {calls : ∀ j, VerifierIn j → Core pureSignature (VerifierOut j)}
    {q rest : Cursor pureSignature} {out : VerifyLoopResult}
    (run : (VerifyLoop.twinDone (t, ev, ctx, vs, n, spelling, op, known, deps, closure, i)).evalWith calls
      (VerifyLoop.twinDone (t, ev, ctx, vs, n, spelling, op, known, deps, closure, i)).entry q = .ok (out, rest)) :
    out = .inl (t, vs) ∨ ∃ verdict rewound,
      out = .inr (core.option.Option.is_some verdict, rewound, vs) ∧
      VerifyTailAny t ev ctx n spelling op known closure verdict rewound q rest := by
  unfold VerifyLoop.twinDone at run
  dsimp only at run
  have early {cursor : Cursor pureSignature}
      (bad : (MBody.lift (Result.ok (.inl (t, vs) : VerifyLoopResult))).evalWith calls
        (MBody.lift (Result.ok (.inl (t, vs) : VerifyLoopResult))).entry cursor = .ok (out, rest)) :
      out = .inl (t, vs) :=
    (Result.ok_injective (MBody.evalWith_lift_ok bad).1).symm
  cases hn : known.nat with
  | none =>
    rw [hn] at run
    exact .inl (early run)
  | some nat =>
    rw [hn] at run
    cases hz : known.nat_zero with
    | none =>
      rw [hz] at run
      exact .inl (early run)
    | some zero =>
      rw [hz] at run
      cases hs : known.nat_succ with
      | none =>
        rw [hs] at run
        exact .inl (early run)
      | some succ =>
        rw [hs] at run
        obtain ⟨mark, checkpoint, run⟩ := bind_lift_ok run
        obtain ⟨unmasked, hmask, run⟩ := bind_lift_ok run
        obtain rfl := Result.ok_injective hmask
        obtain ⟨⟨input, _⟩, beforeEngine, init, run⟩ := MBody.evalWith_bind_ok run
        obtain ⟨blank, _, blankRun, init⟩ := bind_body_ok init
        obtain ⟨inputEq, sameBefore⟩ := MBody.evalWith_lift_ok init
        obtain ⟨inputSame, _⟩ := Prod.mk.inj (Result.ok_injective inputEq)
        subst input
        obtain ⟨hb, heartbeats, run⟩ := bind_lift_ok run
        obtain ⟨en, afterEngine, engineRun, run⟩ := bind_body_ok run
        obtain ⟨⟨one, built⟩, afterOne, oneRun, run⟩ := bind_body_ok run
        obtain ⟨boolean, afterBool, boolRun, run⟩ := bind_body_ok run
        obtain ⟨⟨checked, verdict⟩, afterOp, selectRun, run⟩ := MBody.evalWith_bind_ok run
        have dispatch : VerifyDispatch ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩
            ev n spelling op known closure afterBool (verdict, checked) afterOp := by
          cases op with
          | some arith =>
            obtain ⟨⟨_, _⟩, _, call, finish⟩ := bind_body_ok selectRun
            obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok finish
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
            exact call
          | none =>
            obtain ⟨isString, nameEq, selectRun⟩ := bind_lift_ok selectRun
            cases isString with
            | true =>
              replace selectRun := (evalWith_dite_pos (rfl : true = true)).symm.trans selectRun
              obtain ⟨⟨_, _⟩, _, call, finish⟩ := bind_body_ok selectRun
              obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok finish
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
              exact .inl ⟨nameEq, call⟩
            | false =>
              replace selectRun := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans selectRun
              obtain ⟨size, sizeEq, selectRun⟩ := bind_lift_ok selectRun
              obtain ⟨⟨_, _⟩, _, call, finish⟩ := bind_body_ok selectRun
              obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok finish
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
              exact .inr ⟨nameEq, size, sizeEq, call⟩
        obtain ⟨⟨rewindTerms, store⟩, parts, run⟩ := bind_lift_ok run
        obtain ⟨rewound, _, rewindRun, finish⟩ := bind_body_ok run
        obtain ⟨done, sameCursor⟩ := MBody.evalWith_lift_ok finish
        subst rest
        exact .inr ⟨verdict, rewound, (Result.ok_injective done).symm,
          nat, zero, succ, mark, blank, hb, en, one, built, boolean, checked, rewindTerms,
          beforeEngine, afterEngine, afterOne, afterBool, afterOp,
          hn, hz, hs, checkpoint, heartbeats, sameBefore.symm ▸ blankRun, engineRun,
          oneRun, boolRun, dispatch, ⟨store, parts⟩, rewindRun⟩

theorem nativeVerifyLoop_tailP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {spelling : String} {op : Option native.Op} {known : nbe.Known} {closure : native.Closure}
    {deps : Slice native.Op} {i : Usize} {q rest : Cursor pureSignature}
    (last : ¬ i < deps.len)
    (run : CallRun (Twin.Body.Kernel.native.verify_loop t ev ctx vs n spelling op known deps closure i)
      q (.inr (true, out, after)) rest) :
    after = vs ∧ VerifyTailAny t ev ctx n spelling op known closure (some ()) out q rest := by
  unfold CallRun at run
  rw [Twin.Body.Kernel.native.verify_loop.eq_body] at run
  obtain ⟨calls, _, run⟩ := Body.mutual_local_run _ run
  change (Twin.Body.Kernel.native.verify_loop.member (t, ev, ctx, vs, n, spelling, op, known, deps, closure, i)).evalWith
    calls (Twin.Body.Kernel.native.verify_loop.member (t, ev, ctx, vs, n, spelling, op, known, deps, closure, i)).entry
    q = .ok ((.inr (true, out, after) : VerifyLoopResult), rest) at run
  rw [VerifyLoop.member_split] at run
  dsimp only at run
  rcases native_verify_loop_done ((evalWith_dite_neg last).symm.trans run) with
    impossible | ⟨verdict, rewound, done, tail⟩
  · cases impossible
  · cases verdict with
    | none => cases done
    | some u =>
      cases u
      cases done
      exact ⟨rfl, tail⟩

theorem nativeVerify_knownNatP {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {owner : Option InputId}
    {q rest : Cursor pureSignature} (flat : KnownFlat ev)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.verify t ev ctx vs n
      body.eval body.entry q = .ok ((true, t', after), rest)) :
    ∃ known nat zero succ, nbe.Known.new ev ctx = .ok known ∧
      known.nat = some nat ∧ known.nat_zero = some zero ∧ known.nat_succ = some succ := by
  obtain ⟨_, _, _, known, _, _, _, _, _, before, _, _, _, legalRow, knownRun, _, _, _, loop⟩ :=
    nativeVerify_dependencies_startP legal run
  obtain ⟨_, _, _, _, last, _, terminal⟩ := nativeVerifyLoop_dependenciesP 0#usize t vs before loop
  obtain ⟨_, nat, zero, succ, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hn, hz, hs, _⟩ := nativeVerifyLoop_tailP last terminal
  exact ⟨known, nat, zero, succ, Leap.Host.Transfer.nbe.Known.new_src flat legalRow knownRun, hn, hz, hs⟩

/-- An invariant preserved by each generated authorization is preserved by the recording loop. -/
theorem nativeRecord_loopP {P : term.Terms → NativeVerdicts → Prop}
    {ev : env.Environment} {ctx : synthetic.Context} {ops : Slice U32}
    {t out : term.Terms} {vs after : NativeVerdicts} {i : Usize}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (authorize : ∀ {start next : term.Terms} {before verdicts : NativeVerdicts} {n : U32}
      {accepted : Bool} {q₀ cursor : Cursor pureSignature},
      P start before →
      AllReplies (LegalReply pureClosures owner) q₀ →
      (let body := Twin.Body.Kernel.native.authorized start ev ctx before n
       body.eval body.entry q₀ = .ok ((accepted, next, verdicts), cursor)) →
      P next verdicts)
    (entry : P t vs) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.record_loop ops t ev ctx vs i
      body.eval body.entry q = .ok ((out, after), rest)) :
    P out after := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.record_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice U32 × term.Terms × env.Environment × synthetic.Context × NativeVerdicts × Usize)
      q (out : term.Terms × NativeVerdicts) _ =>
      p.2.2.1 = ev → p.2.2.2.1 = ctx →
      P p.2.1 p.2.2.2.2.1 → AllReplies (LegalReply pureClosures owner) q → P out.1 out.2)
    _ ?_ () _ q (out, after) rest run rfl rfl entry legal
  intro _ ⟨ops, t, ev, ctx, vs, i⟩ calls ih q out rest localRun envEq ctxEq localEntry localLegal
  subst envEq ctxEq
  dsimp only at localRun
  by_cases more : i < ops.len
  · replace localRun := (evalWith_dite_pos more).symm.trans localRun
    obtain ⟨_, _, localRun⟩ := bind_lift_ok localRun
    obtain ⟨⟨_, _, _⟩, mid, step, localRun⟩ := bind_body_ok localRun
    have post := authorize localEntry localLegal step
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    obtain ⟨_, _, localRun⟩ := bind_lift_ok localRun
    exact ih () _ mid out rest (MBody.evalWith_call_ok localRun) rfl rfl post
      (allReplies_suffix (cut ▸ localLegal))
  · replace localRun := (evalWith_dite_neg more).symm.trans localRun
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok localRun
    cases Result.ok_injective eq
    exact localEntry

/-- Recording native verdicts threads the invariant through every authorization subrun. -/
theorem nativeRecord_frameP {P : term.Terms → NativeVerdicts → Prop}
    {ev : env.Environment} {ctx : synthetic.Context} {ops : Slice U32}
    {t out : term.Terms} {vs after : NativeVerdicts}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (authorize : ∀ {start next : term.Terms} {before verdicts : NativeVerdicts} {n : U32}
      {accepted : Bool} {q₀ cursor : Cursor pureSignature},
      P start before →
      AllReplies (LegalReply pureClosures owner) q₀ →
      (let body := Twin.Body.Kernel.native.authorized start ev ctx before n
       body.eval body.entry q₀ = .ok ((accepted, next, verdicts), cursor)) →
      P next verdicts)
    (entry : P t vs) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.record t ev ctx vs ops
      body.eval body.entry q = .ok ((out, after), rest)) :
    P out after := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.record.eq_body] at run
  exact nativeRecord_loopP authorize entry legal run

theorem NativeMatch.natZero {t ev ctx n} (receipt : NativeMatch t ev ctx n) :
    ∃ zero, synthetic.resolve ev ctx (toStr "Nat.zero") = Result.ok (some zero) := by
  induction receipt with
  | run _ _ _ envOK _ known resolve _ _ receipt _ =>
    obtain ⟨observed, _, zero, _, returned, _, zeroAt, _⟩ :=
      nativeVerify_knownNatP envOK.nameMapFlat receipt.legal receipt.returns
    have same := Result.ok_injective (known.symm.trans returned)
    exact ⟨zero, resolve 1 _ _ rfl (by change some _ = some (some zero); rw [same, zeroAt])⟩
  | grow _ _ _ _ heads _ _ ih =>
    obtain ⟨zero, read⟩ := ih
    exact ⟨zero, heads _ (by simp [knownTexts]) _ read⟩
  | shrink => assumption

theorem NativeMatch.queryRow {t ev ctx n} (receipt : NativeMatch t ev ctx n) :
    ∃ d : env.Decl, lookupDeclInMap ev.decls n = .ok (some d) ∧ d.params.val = [] ∧ declSafe d := by
  induction receipt with
  | run _ _ _ envOK _ _ _ _ _ receipt _ => exact receipt.queryRow envOK
  | grow _ _ _ _ _ rows _ ih =>
    obtain ⟨d, read, params, safe⟩ := ih
    exact ⟨d, rows.safe read safe, params, safe⟩
  | shrink => assumption

end Layered.Check
