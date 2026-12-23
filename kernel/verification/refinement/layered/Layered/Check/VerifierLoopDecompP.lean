import Layered.Check.VerifierCalls

/-! Two-result decomposition and mutual induction for the generated native verifier loop. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Leap.Refinement.Fixpoint

namespace Layered.Check

private abbrev VerifierIn := Twin.Body.Kernel.native.authorized.In
private abbrev VerifierOut := Twin.Body.Kernel.native.authorized.Out
private abbrev VerifyLoopResult :=
  (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)

private abbrev CallRun {α : Type} (body : Body pureSignature α)
    (q : Cursor pureSignature) (out : α) (rest : Cursor pureSignature) : Prop :=
  body.eval body.entry q = .ok (out, rest)

private noncomputable abbrev verdictInsert (vs : NativeVerdicts) (n : U32) (yes : Bool) :
    Result (Option Bool × NativeVerdicts) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher vs n yes

private def loopOutPair : VerifyLoopResult → term.Terms × NativeVerdicts
  | .inl p => p
  | .inr (_, t, vs) => (t, vs)

private def loopRelSpec (ev : env.Environment) (ctx : synthetic.Context)
    (owner : Option InputId)
    (Pre : term.Terms → NativeVerdicts → Prop)
    (P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop) :
    ∀ i, VerifierIn i → Cursor pureSignature → VerifierOut i → Cursor pureSignature → Prop
  | ⟨0, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx →
    AllReplies (LegalReply pureClosures owner) q → Pre p.1 p.2.2.2.1 →
    P p.1 p.2.2.2.1 out.2.1 out.2.2
  | ⟨1, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx →
    AllReplies (LegalReply pureClosures owner) q → Pre p.1 p.2.2.2.1 →
    P p.1 p.2.2.2.1 out.2.1 out.2.2
  | ⟨2, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx →
    AllReplies (LegalReply pureClosures owner) q → Pre p.1 p.2.2.2.1 →
    P p.1 p.2.2.2.1 (loopOutPair out).1 (loopOutPair out).2
  | ⟨_ + 3, h⟩, _, _, _, _ => absurd h (by omega)

/-- A group-internal run of the verifier loop with its specification. -/
private abbrev LoopIH (ev : env.Environment) (ctx : synthetic.Context) (owner : Option InputId)
    (Pre : term.Terms → NativeVerdicts → Prop)
    (P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop) :
    ∀ i, VerifierIn i → Cursor pureSignature → VerifierOut i → Cursor pureSignature → Prop :=
  fun j a q w mid =>
    (Body.mutual Twin.Body.Kernel.native.authorized.members j a).eval
      (Body.mutual Twin.Body.Kernel.native.authorized.members j a).entry q = .ok (w, mid) ∧
    loopRelSpec ev ctx owner Pre P j a q w mid

/-- `authorized`: a cache hit keeps the state; a miss verifies and records the verdict. -/
private theorem native_authorized_member {ev : env.Environment} {ctx : synthetic.Context}
    {owner : Option InputId}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (insert : ∀ {t vs out mid after previous n yes q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, out, mid) rest →
      P t vs out mid → verdictInsert mid n yes = .ok (previous, after) →
      P t vs out after)
    (x : VerifierIn 0) :
    MBodySpec (LoopIH ev ctx owner Pre P) (loopRelSpec ev ctx owner Pre P 0 x)
      (Twin.Body.Kernel.native.authorized.members 0 x) := by
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at x
  rcases x with ⟨t, ev', ctx', vs, n⟩
  intro calls ih q out rest run hev hctx legal pre
  dsimp only at hev hctx pre ⊢
  subst ev' ctx'
  change (Twin.Body.Kernel.native.authorized.member (t, ev, ctx, vs, n)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.native.authorized.member at run
  dsimp only at run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached with
  | some yes =>
    obtain ⟨returned, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective returned
    exact refl pre
  | none =>
    dsimp only at run
    obtain ⟨⟨yes, t₁, vs₁⟩, mid, checked, ins⟩ := MBody.evalWith_bind_ok run
    have hCall := ih (1 : Fin 3) (t, ev, ctx, vs, n) q (yes, t₁, vs₁) mid
      (MBody.evalWith_call_ok checked)
    have hVerify : CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, t₁, vs₁) mid := by
      unfold CallRun
      rw [Twin.Body.Kernel.native.verify.eq_body]
      exact hCall.1
    have hMid : P t vs t₁ vs₁ := hCall.2 rfl rfl legal pre
    obtain ⟨insRes, _⟩ := MBody.evalWith_lift_ok ins
    obtain ⟨⟨prev, after⟩, updated, done⟩ := bind_eq_ok insRes
    cases Result.ok_injective done
    exact insert pre legal hVerify hMid updated

private theorem native_verify_run {ev : env.Environment} {ctx : synthetic.Context}
    {owner : Option InputId}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    {t : term.Terms} {ev' : env.Environment} {ctx' : synthetic.Context} {vs : NativeVerdicts} {n : U32}
    {calls : ∀ j, VerifierIn j → Core pureSignature (VerifierOut j)}
    {q rest : Cursor pureSignature} {out : Bool × term.Terms × NativeVerdicts}
    (ih : ∀ j a q w mid, calls j a q = .ok (w, mid) → LoopIH ev ctx owner Pre P j a q w mid)
    (hev : ev' = ev) (hctx : ctx' = ctx)
    (legal : AllReplies (LegalReply pureClosures owner) q) (pre : Pre t vs)
    {body : MBody pureSignature (Fin 3) VerifierIn VerifierOut (Bool × term.Terms × NativeVerdicts)}
    (eq : body = Twin.Body.Kernel.native.verify.member (t, ev', ctx', vs, n))
    (run : body.evalWith calls body.entry q = .ok (out, rest)) :
    P t vs out.2.1 out.2.2 := by
  subst ev ctx body
  rcases nativeVerify_entry (fun i x q w mid h => body_prefix _ _ (ih i x q w mid h).1) legal run with
    refused | ⟨spelling, _, op, known, closure, deps, _, _, _, beforeLoop,
      _, _, _, _, _, _, _, legalBefore, loop, call, done⟩
  · rw [refused]
    exact refl pre
  · have step := (ih (2 : Fin 3) (t, ev', ctx', vs, n, spelling, op, known, deps, closure, 0#usize)
      beforeLoop loop rest call).2 rfl rfl legalBefore pre
    rw [done]
    rcases loop with ⟨t', vs'⟩ | ⟨b, t', vs'⟩ <;> exact step

/-- `verify`: refusals keep the state; a definition runs the dependency loop. -/
private theorem native_verify_member {ev : env.Environment} {ctx : synthetic.Context}
    {owner : Option InputId}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (x : VerifierIn 1) :
    MBodySpec (α := Bool × term.Terms × NativeVerdicts) (LoopIH ev ctx owner Pre P) (loopRelSpec ev ctx owner Pre P 1 x)
      (Twin.Body.Kernel.native.verify.member x) := by
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at x
  rcases x with ⟨t, ev', ctx', vs, n⟩
  generalize heq : Twin.Body.Kernel.native.verify.member (t, ev', ctx', vs, n) = body
  exact fun calls ih q out rest run hev hctx legal pre =>
    native_verify_run (ev := ev) (ctx := ctx) (owner := owner) (Pre := Pre) (P := P)
      (t := t) (ev' := ev') (ctx' := ctx') (vs := vs) (n := n)
      (calls := calls) (q := q) (out := out) (rest := rest) refl ih hev hctx legal pre heq.symm run

/-- A `verify_loop` exit that returns `(t₀, vs₀)` early carries the step relation to its output. -/
private theorem loop_early {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (t : term.Terms) (vs : NativeVerdicts) (calls : ∀ j, VerifierIn j → Core pureSignature (VerifierOut j))
    (out : VerifyLoopResult) (rest : Cursor pureSignature)
    {t₀ : term.Terms} {vs₀ : NativeVerdicts} {q₀ : Cursor pureSignature}
    (hStep : P t vs t₀ vs₀)
    (bad : (MBody.lift (Result.ok (.inl (t₀, vs₀) : VerifyLoopResult))).evalWith calls
      (MBody.lift (Result.ok (.inl (t₀, vs₀) : VerifyLoopResult))).entry q₀ = .ok (out, rest)) :
    P t vs (loopOutPair out).1 (loopOutPair out).2 := by
  obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
  cases Result.ok_injective eq
  exact hStep

/-- One dependency of `verify_loop`: authorize it, then continue with the rest on success. -/
private theorem native_verify_loop_more {ev : env.Environment} {ctx : synthetic.Context}
    {owner : Option InputId}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (preOf : ∀ {t vs out after}, Pre t vs → P t vs out after → Pre out after)
    (trans : ∀ {t₁ vs₁ t₂ vs₂ t₃ vs₃},
      Pre t₁ vs₁ → P t₁ vs₁ t₂ vs₂ → P t₂ vs₂ t₃ vs₃ → P t₁ vs₁ t₃ vs₃)
    {t : term.Terms} {vs : NativeVerdicts} {n : U32} {spelling : String} {op : Option native.Op}
    {known : nbe.Known} {closure : native.Closure}
    {deps : Slice native.Op} {i : Usize} {calls : ∀ j, VerifierIn j → Core pureSignature (VerifierOut j)}
    {q rest : Cursor pureSignature} {out : VerifyLoopResult}
    (ih : ∀ j a q w mid, calls j a q = .ok (w, mid) → LoopIH ev ctx owner Pre P j a q w mid)
    (legal : AllReplies (LegalReply pureClosures owner) q) (pre : Pre t vs)
    (run : (VerifyLoop.twinMore (t, ev, ctx, vs, n, spelling, op, known, deps, closure, i)).evalWith calls
      (VerifyLoop.twinMore (t, ev, ctx, vs, n, spelling, op, known, deps, closure, i)).entry q = .ok (out, rest)) :
    P t vs (loopOutPair out).1 (loopOutPair out).2 := by
  unfold VerifyLoop.twinMore at run
  dsimp only at run
  have early := @loop_early P t vs calls out rest
  obtain ⟨dep, _, run⟩ := bind_lift_ok run
  obtain ⟨text, _, run⟩ := bind_lift_ok run
  obtain ⟨target, _, run⟩ := bind_lift_ok run
  cases target with
  | none => exact early (refl pre) run
  | some target =>
    obtain ⟨⟨b, t₁, vs₁⟩, q₁, launched, run⟩ := MBody.evalWith_bind_ok run
    have hAuth := ih (0 : Fin 3) (t, ev, ctx, vs, target) q (b, t₁, vs₁) q₁
      (MBody.evalWith_call_ok launched)
    have hP1 : P t vs t₁ vs₁ := hAuth.2 rfl rfl legal pre
    cases b with
    | false =>
      replace run := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans run
      exact early hP1 run
    | true =>
      replace run := (evalWith_dite_pos (rfl : true = true)).symm.trans run
      obtain ⟨_, cut⟩ := body_prefix _ _ hAuth.1
      have legal₁ := allReplies_suffix (cut ▸ legal)
      obtain ⟨next, _, again⟩ := bind_lift_ok run
      have hP2 := (ih (2 : Fin 3) (t₁, ev, ctx, vs₁, n, spelling, op, known, deps, closure, next) q₁ out rest
        (MBody.evalWith_call_ok again)).2 rfl rfl legal₁ (preOf pre hP1)
      exact trans pre hP1 hP2

/-- `verify_loop`: each dependency authorization chains, and the end runs the terminal check. -/
private theorem native_verify_loop_member {ev : env.Environment} {ctx : synthetic.Context}
    {owner : Option InputId}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (preOf : ∀ {t vs out after}, Pre t vs → P t vs out after → Pre out after)
    (trans : ∀ {t₁ vs₁ t₂ vs₂ t₃ vs₃},
      Pre t₁ vs₁ → P t₁ vs₁ t₂ vs₂ → P t₂ vs₂ t₃ vs₃ → P t₁ vs₁ t₃ vs₃)
    (tail : ∀ {t vs n spelling op known closure verdict out q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      VerifyTailAny t ev ctx n spelling op known closure verdict out q rest →
      P t vs out vs)
    (x : VerifierIn 2) :
    MBodySpec (LoopIH ev ctx owner Pre P) (loopRelSpec ev ctx owner Pre P 2 x)
      (Twin.Body.Kernel.native.authorized.members 2 x) := by
  intro calls ih q out rest run
  change (Twin.Body.Kernel.native.verify_loop.member x).evalWith calls
    (Twin.Body.Kernel.native.verify_loop.member x).entry q = .ok (out, rest) at run
  change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 × String ×
    Option native.Op × nbe.Known × Slice native.Op × native.Closure × Usize at x
  rcases x with ⟨t, ev', ctx', vs, n, spelling, op, known, deps, closure, i⟩
  intro hev hctx legal pre
  dsimp only at hev hctx pre ⊢
  subst ev' ctx'
  rw [VerifyLoop.member_split] at run
  dsimp only at run
  by_cases more : i < deps.len
  · exact native_verify_loop_more refl preOf trans ih legal pre ((evalWith_dite_pos more).symm.trans run)
  · rcases native_verify_loop_done ((evalWith_dite_neg more).symm.trans run) with
      early | ⟨verdict, rewound, done, checked⟩
    · rw [early]
      exact refl pre
    · rw [done]
      exact tail pre legal checked

/-- Mutual induction over `authorized`, `verify`, and `verify_loop` for both `true` and `false`
verdicts: early refusals keep `(t, vs)` unchanged, dependency authorizations chain via `trans`,
cache writes apply `insert`, and the terminal check runs `VerifyTailAny`. -/
theorem native_verify_mutual_indP {ev : env.Environment} {ctx : synthetic.Context}
    {owner : Option InputId}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (preOf : ∀ {t vs out after}, Pre t vs → P t vs out after → Pre out after)
    (trans : ∀ {t₁ vs₁ t₂ vs₂ t₃ vs₃},
      Pre t₁ vs₁ → P t₁ vs₁ t₂ vs₂ → P t₂ vs₂ t₃ vs₃ → P t₁ vs₁ t₃ vs₃)
    (insert : ∀ {t vs out mid after previous n yes q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, out, mid) rest →
      P t vs out mid → verdictInsert mid n yes = .ok (previous, after) →
      P t vs out after)
    (tail : ∀ {t vs n spelling op known closure verdict out q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      VerifyTailAny t ev ctx n spelling op known closure verdict out q rest →
      P t vs out vs) :
    ∀ i x q out rest,
      (let body := Body.mutual Twin.Body.Kernel.native.authorized.members i x
       body.eval body.entry q = .ok (out, rest)) →
      loopRelSpec ev ctx owner Pre P i x q out rest := by
  refine Body.mutual_spec_of_runs (spec := loopRelSpec ev ctx owner Pre P) _ ?_
  rintro i x
  match i with
  | ⟨0, _⟩ => exact native_authorized_member refl insert x
  | ⟨1, _⟩ => exact native_verify_member refl x
  | ⟨2, _⟩ => exact native_verify_loop_member refl preOf trans tail x
  | ⟨_ + 3, h⟩ => exact absurd h (by omega)

/-- Specialization of `native_verify_mutual_indP` to `native.verify` for either verdict. -/
theorem native_verify_indP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (preOf : ∀ {t vs out after}, Pre t vs → P t vs out after → Pre out after)
    (trans : ∀ {t₁ vs₁ t₂ vs₂ t₃ vs₃},
      Pre t₁ vs₁ → P t₁ vs₁ t₂ vs₂ → P t₂ vs₂ t₃ vs₃ → P t₁ vs₁ t₃ vs₃)
    (insert : ∀ {t vs out mid after previous n yes q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, out, mid) rest →
      P t vs out mid → verdictInsert mid n yes = .ok (previous, after) →
      P t vs out after)
    (tail : ∀ {t vs n spelling op known closure verdict out q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      VerifyTailAny t ev ctx n spelling op known closure verdict out q rest →
      P t vs out vs)
    (pre : Pre t vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (accepted, out, after) rest) :
    P t vs out after := by
  unfold CallRun at run
  rw [Twin.Body.Kernel.native.verify.eq_body] at run
  exact native_verify_mutual_indP refl preOf trans insert tail
    1 (t, ev, ctx, vs, n) q (accepted, out, after) rest run rfl rfl legal pre

/-- Specialization of `native_verify_mutual_indP` to `native.authorized` for either verdict. -/
theorem native_authorized_indP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (preOf : ∀ {t vs out after}, Pre t vs → P t vs out after → Pre out after)
    (trans : ∀ {t₁ vs₁ t₂ vs₂ t₃ vs₃},
      Pre t₁ vs₁ → P t₁ vs₁ t₂ vs₂ → P t₂ vs₂ t₃ vs₃ → P t₁ vs₁ t₃ vs₃)
    (insert : ∀ {t vs out mid after previous n yes q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, out, mid) rest →
      P t vs out mid → verdictInsert mid n yes = .ok (previous, after) →
      P t vs out after)
    (tail : ∀ {t vs n spelling op known closure verdict out q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      VerifyTailAny t ev ctx n spelling op known closure verdict out q rest →
      P t vs out vs)
    (pre : Pre t vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : CallRun (Twin.Body.Kernel.native.authorized t ev ctx vs n) q (accepted, out, after) rest) :
    P t vs out after := by
  unfold CallRun at run
  rw [Twin.Body.Kernel.native.authorized.eq_body] at run
  exact native_verify_mutual_indP refl preOf trans insert tail
    0 (t, ev, ctx, vs, n) q (accepted, out, after) rest run rfl rfl legal pre

end Layered.Check
