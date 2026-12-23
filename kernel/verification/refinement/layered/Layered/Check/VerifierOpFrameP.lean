import Layered.Check.VerifierOpLoopsP
import Layered.Check.VerifierEngineP
import Layered.Check.VerifierLoopDecompP
import Layered.Check.ArcLaw

/-! Frames of the verifier's methods that run its loops, up to the operation check `op`, each from the
frames of the methods it calls. -/

set_option autoImplicit false
set_option maxErrors 2000

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Accessors Leap.Statement

namespace Layered.Check.VFP

begin_verifier_frameP bits_function_schemas 8 :
    ∀ {rows Δ} {self out : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature},
      VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.native.Verifier.bits_function_schemas self b function values).eval (Twin.Body.Kernel.native.Verifier.bits_function_schemas self b function values).entry q = Result.ok ((res, out), rest) →
      Live self function →
      Step self out ∧ (res = some () → VS rows Δ out) =>
  intro rows Δ self out b function values res o q rest hv legal call h_function
  vstartP Twin.Body.Kernel.native.Verifier.bits_function_schemas.eq_body

split_verifier_frameP bits_function_schemas 8
split_verifier_frameP bits_function_schemas 8
split_verifier_frameP bits_function_schemas 8
split_verifier_frameP bits_function_schemas 8

theorem bits_function_schemas {rows Δ} {self out : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_function_schemas self b function values).eval (Twin.Body.Kernel.native.Verifier.bits_function_schemas self b function values).entry q = Result.ok ((res, out), rest))
    (h_function : Live self function := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP bits_function_schemas

theorem decides_bool {rows Δ} {self out : native.Verifier} {l : native.Logic} {eq : Std.U32} {dec_eq_bool : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decides_bool self l eq dec_eq_bool).eval (Twin.Body.Kernel.native.Verifier.decides_bool self l eq dec_eq_bool).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.decides_bool.eq_body
  vrunP

begin_verifier_frameP dite_schemas 8 :
    ∀ {rows Δ} {self out : native.Verifier} {l : native.Logic} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature},
      VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.native.Verifier.dite_schemas self l).eval (Twin.Body.Kernel.native.Verifier.dite_schemas self l).entry q = Result.ok ((res, out), rest) →
      Step self out ∧ (res = some () → VS rows Δ out) =>
  intro rows Δ self out l res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.dite_schemas.eq_body

split_verifier_frameP dite_schemas 8
split_verifier_frameP dite_schemas 8
split_verifier_frameP dite_schemas 8
split_verifier_frameP dite_schemas 8

theorem dite_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.dite_schemas self l).eval (Twin.Body.Kernel.native.Verifier.dite_schemas self l).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP dite_schemas

theorem fix_common {rows Δ} {self out : native.Verifier} {c : native.Closure} {res : Option (native.Logic × native.Fuel × native.Fix)} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_common self c).eval (Twin.Body.Kernel.native.Verifier.fix_common self c).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (∀ x, res = some x → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fix_common.eq_body
  vrunP

def bitwiseProofName (takesM : Bool) : Str :=
  if takesM then toStr "Nat.bitwise._unary._proof_1" else toStr "Nat.bitwise_rec_lemma"

/-- The closure lookup selects the two-argument `Nat.bitwise_rec_lemma` first and falls back to the
three-argument `Nat.bitwise._unary._proof_1` only when absent, returning the chosen handle and shape
once. When neither is in the closure, the verifier is unchanged and declines this operation. -/
theorem bitwiseProofGet (v : native.Verifier) (c : native.Closure)
    {o3 : Option U32}
    {s : Sum (native.Verifier × U32 × Bool) (Option Unit × native.Verifier)}
    (lookup : (match o3 with
      | none => do
        let o4 ← native.Closure.get c (toStr "Nat.bitwise._unary._proof_1")
        match o4 with
        | some id => Result.ok (Sum.inl (v, id, true))
        | none => Result.ok (Sum.inr (none, v))
      | some id => Result.ok (Sum.inl (v, id, false))) = Result.ok s)
    (hrec : native.Closure.get c (toStr "Nat.bitwise_rec_lemma") = Result.ok o3) :
    s = .inr (none, v) ∨
    (∃ id takesM, native.Closure.get c (bitwiseProofName takesM) = Result.ok (some id) ∧
      s = .inl (v, id, takesM)) := by
  cases o3 with
  | some id => exact .inr ⟨id, false, hrec, (Result.ok_injective lookup).symm⟩
  | none =>
    obtain ⟨o4, ho4, hret⟩ := bind_eq_ok lookup
    cases o4 with
    | none => exact .inl (Result.ok_injective hret).symm
    | some id => exact .inr ⟨id, true, ho4, (Result.ok_injective hret).symm⟩

theorem bitwise {rows Δ} {self out : native.Verifier} {op : Std.U32} {env1 : env.Environment} {c : native.Closure} {values : Array Bool 4#usize} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bitwise self op env1 c values).eval (Twin.Body.Kernel.native.Verifier.bitwise self op env1 c values).entry q = Result.ok ((res, out), rest))
    (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  rw [Twin.Body.Kernel.native.Verifier.bitwise.eq_body] at call
  obtain ⟨⟨o0, w0⟩, q0, h0, call⟩ := body_bind_ok call
  obtain ⟨_, cut0⟩ := body_prefix _ _ h0
  have legal0 := allReplies_suffix (cut0 ▸ legal)
  obtain ⟨g0, hvs0⟩ := VFP.fix_common hv legal h0
  cases o0 with
  | none =>
    obtain ⟨h, _⟩ := body_lift_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨g0, fun hc => by cases hc⟩
  | some x0 =>
    have hv0 := hvs0 x0 rfl
    have he0 := h_env1.lift g0
    obtain ⟨o1, _, call⟩ := body_bind_lift_ok call; cases o1 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v1 =>
    obtain ⟨o2, _, call⟩ := body_bind_lift_ok call; cases o2 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v2 =>
    obtain ⟨o3, hrec, call⟩ := body_bind_lift_ok call
    obtain ⟨s, pick, call⟩ := body_bind_lift_ok call
    rcases bitwiseProofGet w0 c pick hrec with rfl | ⟨_, _, _, rfl⟩
    · obtain ⟨h, _⟩ := body_lift_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨g0, fun hc => by cases hc⟩
    obtain ⟨o4, _, call⟩ := body_bind_lift_ok call; cases o4 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v4 =>
    obtain ⟨o5, _, call⟩ := body_bind_lift_ok call; cases o5 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v5 =>
    obtain ⟨o6, _, call⟩ := body_bind_lift_ok call; cases o6 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v6 =>
    obtain ⟨o7, _, call⟩ := body_bind_lift_ok call; cases o7 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v7 =>
    obtain ⟨o8, q8, h8, call⟩ := body_bind_ok call
    obtain ⟨_, cut8⟩ := body_prefix _ _ h8
    have legal8 := allReplies_suffix (cut8 ▸ legal0)
    have hf8 := VFP.fix_functional_live hv0 he0 legal0 h8
    cases o8 with
    | none =>
      obtain ⟨h, _⟩ := body_lift_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨g0, fun hc => by cases hc⟩
    | some p8 =>
      rcases p8 with ⟨dOpt, b8⟩
      obtain ⟨hb8, hd8⟩ := hf8 (dOpt, b8) rfl
      cases dOpt with
      | none =>
        obtain ⟨h, _⟩ := body_lift_ok call
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨g0, fun hc => by cases hc⟩
      | some d8 =>
        have hliveD8 : Live w0 d8 := hd8 d8 rfl
        have hliveB8 : Live w0 b8 := hb8
        obtain ⟨⟨lamNode, t9⟩, q9, h9, call⟩ := body_bind_ok call
        obtain ⟨_, cut9⟩ := body_prefix _ _ h9
        have legal := allReplies_suffix (cut9 ▸ legal8)
        obtain ⟨g9, hv1, hlive9⟩ := VFP.lam_node hv0 legal8 h9 hliveD8 hliveB8
        have g1 := g0.trans g9
        have he1 := he0.lift g9
        obtain ⟨o10, q10, h10, call⟩ := body_bind_ok call
        obtain ⟨_, cut10⟩ := body_prefix _ _ h10
        have legal10 := allReplies_suffix (cut10 ▸ legal)
        have hlive10 := VFP.bitwise_function_live hv1 he1 legal h10
        have hv := hv1
        have g0 := g1
        have legal := legal10
        have h := call
        clear call hv0 hvs0 he0 legal0 legal8 hv1 g1 he1
        vrunP

theorem gcd {rows Δ} {self out : native.Verifier} {op : Std.U32} {env1 : env.Environment} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.gcd self op env1 c).eval (Twin.Body.Kernel.native.Verifier.gcd self op env1 c).entry q = Result.ok ((res, out), rest))
    (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.gcd.eq_body
  vrunP

theorem decides_le {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decides_le self l f c).eval (Twin.Body.Kernel.native.Verifier.decides_le self l f c).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.decides_le.eq_body
  vrunP

theorem fuel_recursion {rows Δ} {self out : native.Verifier} {c : native.Closure} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_recursion self c r).eval (Twin.Body.Kernel.native.Verifier.fuel_recursion self c r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_recursion.eq_body
  vrunP

theorem modulo {rows Δ} {self out : native.Verifier} {op : Std.U32} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.modulo self op c).eval (Twin.Body.Kernel.native.Verifier.modulo self op c).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.modulo.eq_body
  vrunP

theorem op {rows Δ} {self out : native.Verifier} {op : native.Op} {n : Std.U32} {env1 : env.Environment} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.op self op n env1 c).eval (Twin.Body.Kernel.native.Verifier.op self op n env1 c).entry q = Result.ok ((res, out), rest))
    (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.op.eq_body
  vrunP

begin_verifier_frameP bytes 19 :
  ∀ {rows Δ} {self out : native.Verifier} {k : nbe.Known} {res : Option native.literals.Bytes} {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.native.literals.Verifier.bytes self k).eval
        (Twin.Body.Kernel.native.literals.Verifier.bytes self k).entry q = Result.ok ((res, out), rest) →
    Step self out ∧ VS rows Δ out ∧ ∀ b, res = some b →
        Live out b.byte ∧ Live out b.list ∧ Live out b.nil ∧ Live out b.cons ∧
        Live out b.of_nat ∧ Live out b.array ∧ Live out b.mk =>
  intro rows Δ self out k res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.literals.Verifier.bytes.eq_body

theorem bytes {rows Δ} {self out : native.Verifier} {k : nbe.Known} {res : Option native.literals.Bytes} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.bytes self k).eval
        (Twin.Body.Kernel.native.literals.Verifier.bytes self k).entry q = Result.ok ((res, out), rest))
    : Step self out ∧ VS rows Δ out ∧ ∀ b, res = some b →
        Live out b.byte ∧ Live out b.list ∧ Live out b.nil ∧ Live out b.cons ∧
        Live out b.of_nat ∧ Live out b.array ∧ Live out b.mk := by
  finish_verifier_frameP bytes

theorem pack_bytes {rows Δ} {self out : native.Verifier} {b : native.literals.Bytes} {xs : U32} {res : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.pack_bytes self b xs).eval
        (Twin.Body.Kernel.native.literals.Verifier.pack_bytes self b xs).entry q = Result.ok ((res, out), rest))
    (h_array : Live self b.array := by vlive)
    (h_mk : Live self b.mk := by vlive)
    (h_xs : Live self xs := by vlive)
    : Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.literals.Verifier.pack_bytes.eq_body
  vrunP

begin_verifier_frameP byte_schemas 27 :
  ∀ {rows Δ} {self out : native.Verifier} {k : nbe.Known} {n : U32} {c : native.Closure} {size : Bool} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.native.literals.Verifier.byte_schemas self k n c size).eval
        (Twin.Body.Kernel.native.literals.Verifier.byte_schemas self k n c size).entry q = Result.ok ((res, out), rest) →
    Step self out ∧ (res = some () → VS rows Δ out) =>
  intro rows Δ self out k n c size res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.literals.Verifier.byte_schemas.eq_body

split_verifier_frameP byte_schemas 16

theorem byte_schemas {rows Δ} {self out : native.Verifier} {k : nbe.Known} {n : U32} {c : native.Closure} {size : Bool} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.byte_schemas self k n c size).eval
        (Twin.Body.Kernel.native.literals.Verifier.byte_schemas self k n c size).entry q = Result.ok ((res, out), rest))
    : Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP byte_schemas

/-- The scan of the two branches can refuse or pass control to substitution.
It cannot return a term handle of its own. -/
private theorem open_else_scan {iter : core.array.iter.IntoIter U32 2#usize} {t : term.Terms}
    {q rest : Cursor pureSignature} {r : Sum Unit (Option U32)}
    (call : (Twin.Body.Kernel.native.literals.Verifier.open_else_loop0_loop0 iter t).eval
      (Twin.Body.Kernel.native.literals.Verifier.open_else_loop0_loop0 iter t).entry q = Result.ok (r, rest)) :
    ∀ x, r = .inr x → x = none := by
  rw [Twin.Body.Kernel.native.literals.Verifier.open_else_loop0_loop0.eq_body] at call
  refine Body.mutual_spec (In := fun _ : Unit => core.array.iter.IntoIter U32 2#usize × term.Terms)
    (Out := fun _ => Sum Unit (Option U32)) (spec := fun (_ : Unit) _ _ out _ => ∀ x, out = .inr x → x = none)
    _ ?_ () _ q r rest call
  intro _ ⟨it, ts⟩ calls ih qc out tail h
  obtain ⟨⟨next, it'⟩, _, h⟩ := bind_lift_ok h
  cases next with
  | none =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h
    intro x hx; cases hx
  | some e =>
    obtain ⟨_, _, h⟩ := bind_lift_ok h
    obtain ⟨_, _, _, h⟩ := bind_body_ok h
    obtain ⟨_, _, _, h⟩ := MBody.evalWith_bind_ok h
    obtain ⟨yes, _, h⟩ := bind_lift_ok h
    cases yes with
    | none =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h
      rintro x hx; cases hx; rfl
    | some _ => exact ih () _ _ _ _ (MBody.evalWith_call_ok h)

private def ElseHeadResult (o : Option InputId) (t : term.Terms) (other n : U32)
    (r : Sum (U32 × term.Terms) (Sum (Option U32) (Option U32))) : Prop :=
    match r with
    | .inl p => ∃ a b, AllReplies (LegalReply pureClosures o) a ∧
        (Twin.Body.Kernel.term.Terms.subst t other n).eval
          (Twin.Body.Kernel.term.Terms.subst t other n).entry a = Result.ok (p, b)
    | .inr (.inl x) | .inr (.inr x) => x = none

/-- Following the head of the conditional either refuses or runs one substitution
on its other branch and the given argument. -/
private theorem open_else_head {iter : core.ops.range.Range I32} {dite n body head other : U32}
    {t : term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    {r : Sum (U32 × term.Terms) (Sum (Option U32) (Option U32))}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.literals.Verifier.open_else_loop0 iter dite n t body head other).eval
      (Twin.Body.Kernel.native.literals.Verifier.open_else_loop0 iter dite n t body head other).entry q =
        Result.ok (r, rest)) :
    ElseHeadResult o t other n r := by
  rw [Twin.Body.Kernel.native.literals.Verifier.open_else_loop0.eq_body] at call
  refine Body.mutual_spec
    (In := fun _ : Unit => core.ops.range.Range I32 × U32 × U32 × term.Terms × U32 × U32 × U32)
    (Out := fun _ => Sum (U32 × term.Terms) (Sum (Option U32) (Option U32)))
    (spec := fun (_ : Unit) p qc out _ => AllReplies (LegalReply pureClosures o) qc →
      ElseHeadResult o p.2.2.2.1 p.2.2.2.2.2.2 p.2.2.1 out)
    _ ?_ () (iter, dite, n, t, body, head, other) q r rest call legal
  intro _ ⟨it, d, arg, ts, b, hd, rhs⟩ calls ih qc out tail h hq
  obtain ⟨⟨next, it'⟩, _, h⟩ := bind_lift_ok h
  cases next with
  | none =>
    obtain ⟨_, _, h⟩ := bind_lift_ok h
    obtain ⟨_, _, view, h⟩ := bind_body_ok h
    obtain ⟨_, _, h⟩ := bind_lift_ok h
    obtain ⟨yes, _, h⟩ := bind_lift_ok h
    cases yes with
    | none =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h
      rfl
    | some _ =>
      obtain ⟨_, _, h⟩ := bind_lift_ok h
      obtain ⟨scan, _, checked, h⟩ := bind_body_ok h
      cases scan with
      | inl _ =>
        obtain ⟨⟨i, t'⟩, _, sub, h⟩ := bind_body_ok h
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h
        obtain ⟨_, cut⟩ := body_prefix _ _ view
        have hq' := allReplies_suffix (cut ▸ hq)
        obtain ⟨_, cut'⟩ := body_prefix _ _ checked
        exact ⟨_, _, allReplies_suffix (cut' ▸ hq'), sub⟩
      | inr x =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h
        exact open_else_scan checked x rfl
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_lift_ok h
    obtain ⟨nv, _, view, h⟩ := bind_body_ok h
    obtain ⟨_, cut⟩ := body_prefix _ _ view
    have hq' := allReplies_suffix (cut ▸ hq)
    cases nv with
    | App f _ => exact ih () (it', d, arg, ts, b, f, rhs) _ _ _ (MBody.evalWith_call_ok h) hq'
    | _ => obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h; cases Result.ok_injective h; rfl

/-- A successful handle comes from substituting into the operand of the
application under the lambda. Every refusal keeps the input verifier. -/
theorem open_else_read {self out : native.Verifier} {value dite n : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {res : Option U32}
    (store : StoreOK self.en.t.u.levels self.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.literals.Verifier.open_else self value dite n).eval
      (Twin.Body.Kernel.native.literals.Verifier.open_else self value dite n).entry q =
        Result.ok ((res, out), rest)) :
    (res = none ∧ out = self) ∨ ∃ domain body head other i t a b,
      termCell self.en.t.scope value.val = some (.Lam domain body) ∧
      termCell self.en.t.scope body.val = some (.App head other) ∧ Live self other ∧
      AllReplies (LegalReply pureClosures o) a ∧
      (Twin.Body.Kernel.term.Terms.subst self.en.t other n).eval
        (Twin.Body.Kernel.term.Terms.subst self.en.t other n).entry a = Result.ok ((i, t), b) ∧
      res = some i ∧ out = {self with en := {self.en with t}} := by
  rw [Twin.Body.Kernel.native.literals.Verifier.open_else.eq_body] at call
  obtain ⟨_, hd, h⟩ := body_bind_lift_ok call
  cases terms_deref_eq hd
  obtain ⟨nv, _, view, h⟩ := body_bind_ok h
  have lamCell := view_node_spec store.terms.store.packed store.terms.store.extra
    (Leap.Host.Transfer.scope_backend.Storage.view_node_src
      store.terms.store.packed store.terms.store.extra legal view)
  obtain ⟨_, cut⟩ := body_prefix _ _ view
  have hq := allReplies_suffix (cut ▸ legal)
  cases nv <;> try (obtain ⟨h, _⟩ := body_lift_ok h; cases Result.ok_injective h; exact .inl ⟨rfl, rfl⟩)
  obtain ⟨_, hd, h⟩ := body_bind_lift_ok h
  cases terms_deref_eq hd
  obtain ⟨nv, _, app, h⟩ := body_bind_ok h
  have appCell := view_node_spec store.terms.store.packed store.terms.store.extra
    (Leap.Host.Transfer.scope_backend.Storage.view_node_src
      store.terms.store.packed store.terms.store.extra hq app)
  obtain ⟨_, cut⟩ := body_prefix _ _ app
  have hq' := allReplies_suffix (cut ▸ hq)
  cases nv <;> try (obtain ⟨h, _⟩ := body_lift_ok h; cases Result.ok_injective h; exact .inl ⟨rfl, rfl⟩)
  have live := (view_operands (v := self) store hq app).1 _ _ rfl
  obtain ⟨r, _, scan, h⟩ := body_bind_ok h
  have post := open_else_head hq' scan
  obtain ⟨h, _⟩ := body_lift_ok h
  rcases r with ⟨i, t⟩ | (x | x)
  · obtain ⟨a, b, good, sub⟩ := post
    cases Result.ok_injective h
    exact .inr ⟨_, _, _, _, i, t, a, b, lamCell, appCell, live, good, sub, rfl, rfl⟩
  all_goals
    change x = none at post
    subst x
    cases Result.ok_injective h
    exact .inl ⟨rfl, rfl⟩

theorem open_else {rows Δ} {self out : native.Verifier} {value dite n : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {res : Option U32}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.open_else self value dite n).eval
      (Twin.Body.Kernel.native.literals.Verifier.open_else self value dite n).entry q =
        Result.ok ((res, out), rest))
    (hn : Live self n := by vlive) :
    Step self out ∧ VS rows Δ out ∧ ∀ x, res = some x → Live out x := by
  rcases open_else_read hv.store legal call with ⟨rfl, rfl⟩ |
    ⟨_, _, _, other, i, t, _, _, _, _, live, good, sub, rfl, rfl⟩
  · exact ⟨Step.refl hv, hv, by intro x h; cases h⟩
  obtain ⟨step, state, hi⟩ := VFP.subst hv good sub live hn
  exact ⟨step, state, by rintro x h; cases h; exact hi⟩

begin_verifier_frameP utf8_branch_loop 9 :
  ∀ {rows Δ} {self : native.Verifier} {b : native.literals.Bytes} {n : Std.U32} {len
    : Std.U32} {add : Std.U32} {div : Std.U32} {modulo : Std.U32} {xs : Std.U32} {i : Std.U32} {res :
    Std.U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop self b n len add div modulo xs i).eval
      (Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop self b n len add div modulo xs i).entry q =
        Result.ok (res, rest) →
    Live self b.of_nat →
    Live self b.cons →
    Live self n →
    Live self xs →
    Step self res.2 ∧ VS rows Δ res.2 ∧ Live res.2 res.1 =>
  intro rows Δ self b n len add div modulo xs i res o q rest hv legal call h_b_of_nat h_b_cons h_n h_xs
  rw [Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop.eq_body] at call
  refine Body.mutual_spec
    (In := fun _ : Unit => native.Verifier × native.literals.Bytes × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 ×
      Std.U32)
    (Out := fun _ => Std.U32 × native.Verifier)
    (spec := fun (_ : Unit) p qc r _ =>
      VS rows Δ p.1 → AllReplies (LegalReply pureSessionProgram.closures o) qc →
      Live p.1 p.2.1.of_nat → Live p.1 p.2.1.cons → Live p.1 p.2.2.1 → Live p.1 p.2.2.2.2.2.2.2.1 → Step p.1 r.2
        ∧ VS rows Δ r.2 ∧ Live r.2 r.1)
    _ ?_ () _ q res rest call hv legal h_b_of_nat h_b_cons h_n h_xs
  clear * - rows Δ o
  intro _ ⟨self, b, n, len, add, div, modulo, xs, i⟩ calls ih qc res rest h hv legal h_b_of_nat h_b_cons h_n
    h_xs
  dsimp only at h hv h_b_of_nat h_b_cons h_n h_xs ⊢
  have g0 := Step.refl hv
  guard_hyp ih : _
  guard_hyp legal : AllReplies (LegalReply pureSessionProgram.closures o) qc
  guard_hyp g0 : Step self self

theorem utf8_branch_loop {rows Δ} {self : native.Verifier} {b : native.literals.Bytes} {n : Std.U32} {len
    : Std.U32} {add : Std.U32} {div : Std.U32} {modulo : Std.U32} {xs : Std.U32} {i : Std.U32} {res :
    Std.U32 × native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop self b n len add div modulo xs i).eval
      (Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop self b n len add div modulo xs i).entry q =
        Result.ok (res, rest))
    (h_b_of_nat : Live self b.of_nat := by vlive)
    (h_b_cons : Live self b.cons := by vlive)
    (h_n : Live self n := by vlive)
    (h_xs : Live self xs := by vlive) :
    Step self res.2 ∧ VS rows Δ res.2 ∧ Live res.2 res.1 := by
  finish_verifier_frameP utf8_branch_loop

theorem utf8_branch {rows Δ} {self out : native.Verifier} {b : native.literals.Bytes} {n : Std.U32} {len :
    Std.U32} {ops : Array Std.U32 3#usize} {res : Std.U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.utf8_branch self b n len ops).eval
      (Twin.Body.Kernel.native.literals.Verifier.utf8_branch self b n len ops).entry q = Result.ok ((res, out),
        rest))
    (h_b_of_nat : Live self b.of_nat := by vlive)
    (h_b_cons : Live self b.cons := by vlive)
    (h_b_nil : Live self b.nil := by vlive)
    (h_n : Live self n := by vlive) :
    Step self out ∧ VS rows Δ out ∧ Live out res := by
  vstartP Twin.Body.Kernel.native.literals.Verifier.utf8_branch.eq_body
  vrunP

theorem char_schemas_loop0_loop0 {rows Δ} {iter : core.array.iter.IntoIter (Std.U32 × Std.U32) 3#usize}
    {self : native.Verifier} {b : native.literals.Bytes} {ops : Array Std.U32 3#usize} {n : Std.U32} {le :
    Std.U32} {dec : Std.U32} {ite : Std.U32} {rhs : Std.U32} {res : native.Verifier × Std.U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0 iter self b ops n le dec ite
      rhs).eval
      (Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0 iter self b ops n le dec ite
        rhs).entry q = Result.ok (res, rest))
    (h_b_of_nat : Live self b.of_nat := by vlive)
    (h_b_cons : Live self b.cons := by vlive)
    (h_b_nil : Live self b.nil := by vlive)
    (h_b_list : Live self b.list := by vlive)
    (h_n : Live self n := by vlive)
    (h_ite : Live self ite := by vlive)
    (h_rhs : Live self rhs := by vlive) :
    Step self res.1 ∧ VS rows Δ res.1 ∧ Live res.1 res.2 := by
  rw [Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0.eq_body] at call
  refine Body.mutual_spec
    (In := fun _ : Unit => core.array.iter.IntoIter (Std.U32 × Std.U32) 3#usize × native.Verifier × native.literals.Bytes × Array
      Std.U32 3#usize × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32)
    (Out := fun _ => native.Verifier × Std.U32)
    (spec := fun (_ : Unit) p qc r _ =>
      VS rows Δ p.2.1 → AllReplies (LegalReply pureSessionProgram.closures o) qc →
      Live p.2.1 p.2.2.1.of_nat → Live p.2.1 p.2.2.1.cons → Live p.2.1 p.2.2.1.nil → Live p.2.1 p.2.2.1.list →
        Live p.2.1 p.2.2.2.2.1 → Live p.2.1 p.2.2.2.2.2.2.2.1 → Live p.2.1 p.2.2.2.2.2.2.2.2 → Step p.2.1
        r.1 ∧ VS rows Δ r.1 ∧ Live r.1 r.2)
    _ ?_ () _ q res rest call hv legal h_b_of_nat h_b_cons h_b_nil h_b_list h_n h_ite h_rhs
  clear * - rows Δ o
  intro _ ⟨iter, self, b, ops, n, le, dec, ite, rhs⟩ calls ih qc res rest h hv legal h_b_of_nat h_b_cons
    h_b_nil h_b_list h_n h_ite h_rhs
  dsimp only at h hv h_b_of_nat h_b_cons h_b_nil h_b_list h_n h_ite h_rhs ⊢
  have g0 := Step.refl hv
  guard_hyp ih : _
  guard_hyp legal : AllReplies (LegalReply pureSessionProgram.closures o) qc
  guard_hyp g0 : Step self self
  vrunLoopP

begin_verifier_frameP char_schemas_loop0 25 :
  ∀ {rows Δ} {iter : core.array.iter.IntoIter Std.U32 3#usize} {self :
    native.Verifier} {env1 : env.Environment} {k : nbe.Known} {c : native.Closure} {b :
    native.literals.Bytes} {char_ : Std.U32} {nat : Std.U32} {ops : Array Std.U32 3#usize} {res : Sum
    ((Option Unit) × native.Verifier) ((Option Unit) × native.Verifier)}
    {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0 iter self env1 k c b char_ nat
      ops).eval
      (Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0 iter self env1 k c b char_ nat ops).entry q
        = Result.ok (res, rest) →
    Live self b.of_nat →
    Live self b.cons →
    Live self b.nil →
    Live self b.list →
    Live self char_ →
    Live self nat →
    Step self (charResult res).2 ∧ ((charResult res).1 = some () → VS rows Δ (charResult res).2) =>
  intro rows Δ iter self env1 k c b char_ nat ops res o q rest hv legal call h_b_of_nat h_b_cons h_b_nil
    h_b_list h_char_ h_nat
  rw [Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0.eq_body] at call
  refine Body.mutual_spec
    (In := fun _ : Unit => core.array.iter.IntoIter Std.U32 3#usize × native.Verifier × env.Environment × nbe.Known × native.Closure
      × native.literals.Bytes × Std.U32 × Std.U32 × Array Std.U32 3#usize)
    (Out := fun _ => Sum ((Option Unit) × native.Verifier) ((Option Unit) × native.Verifier))
    (spec := fun (_ : Unit) p qc r _ =>
      VS rows Δ p.2.1 → AllReplies (LegalReply pureSessionProgram.closures o) qc →
      Live p.2.1 p.2.2.2.2.2.1.of_nat → Live p.2.1 p.2.2.2.2.2.1.cons → Live p.2.1 p.2.2.2.2.2.1.nil → Live
        p.2.1 p.2.2.2.2.2.1.list → Live p.2.1 p.2.2.2.2.2.2.1 → Live p.2.1 p.2.2.2.2.2.2.2.1 → Step p.2.1
        (charResult r).2 ∧ ((charResult r).1 = some () → VS rows Δ (charResult r).2))
    _ ?_ () _ q res rest call hv legal h_b_of_nat h_b_cons h_b_nil h_b_list h_char_ h_nat
  clear * - rows Δ o
  intro _ ⟨iter, self, env1, k, c, b, char_, nat, ops⟩ calls ih qc res rest h hv legal h_b_of_nat h_b_cons
    h_b_nil h_b_list h_char_ h_nat
  dsimp only at h hv h_b_of_nat h_b_cons h_b_nil h_b_list h_char_ h_nat ⊢
  have g0 := Step.refl hv
  guard_hyp ih : _
  guard_hyp legal : AllReplies (LegalReply pureSessionProgram.closures o) qc
  guard_hyp g0 : Step self self

split_verifier_frameP char_schemas_loop0 21
split_verifier_frameP char_schemas_loop0 24

theorem char_schemas_loop0 {rows Δ} {iter : core.array.iter.IntoIter Std.U32 3#usize} {self :
    native.Verifier} {env1 : env.Environment} {k : nbe.Known} {c : native.Closure} {b :
    native.literals.Bytes} {char_ : Std.U32} {nat : Std.U32} {ops : Array Std.U32 3#usize} {res : Sum
    ((Option Unit) × native.Verifier) ((Option Unit) × native.Verifier)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0 iter self env1 k c b char_ nat
      ops).eval
      (Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0 iter self env1 k c b char_ nat ops).entry q
        = Result.ok (res, rest))
    (h_b_of_nat : Live self b.of_nat := by vlive)
    (h_b_cons : Live self b.cons := by vlive)
    (h_b_nil : Live self b.nil := by vlive)
    (h_b_list : Live self b.list := by vlive)
    (h_char_ : Live self char_ := by vlive)
    (h_nat : Live self nat := by vlive) :
    Step self (charResult res).2 ∧ ((charResult res).1 = some () → VS rows Δ (charResult res).2) := by
  finish_verifier_frameP char_schemas_loop0

theorem char_schemas {rows Δ} {self out : native.Verifier} {env1 : env.Environment} {k : nbe.Known} {c :
    native.Closure} {b : native.literals.Bytes} {char_ : Std.U32} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.char_schemas self env1 k c b char_).eval
      (Twin.Body.Kernel.native.literals.Verifier.char_schemas self env1 k c b char_).entry q = Result.ok ((res,
        out), rest))
    (h_b_of_nat : Live self b.of_nat := by vlive)
    (h_b_cons : Live self b.cons := by vlive)
    (h_b_nil : Live self b.nil := by vlive)
    (h_b_list : Live self b.list := by vlive)
    (h_char_ : Live self char_ := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.literals.Verifier.char_schemas.eq_body
  vrunP

begin_verifier_frameP connective_schemas 25 :
  ∀ {rows Δ} {self out : native.Verifier} {env1 : env.Environment} {l :
    native.Logic} {c : native.Closure} {and : Bool} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.native.literals.Verifier.connective_schemas self env1 l c and).eval
      (Twin.Body.Kernel.native.literals.Verifier.connective_schemas self env1 l c and).entry q = Result.ok
        ((res, out), rest) →
    Step self out ∧ (res = some () → VS rows Δ out) =>
  intro rows Δ self out env1 l c and res o q rest hv legal call
  let run (b : Body pureSignature (Option Unit × native.Verifier)) := b.eval b.entry q
  change run (Twin.Body.Kernel.native.literals.Verifier.connective_schemas self env1 l c and) = _ at call
  rw [Twin.Body.Kernel.native.literals.Verifier.connective_schemas.eq_body] at call
  have g0 := Step.refl hv
  guard_hyp legal : AllReplies (LegalReply pureSessionProgram.closures o) q
  guard_hyp g0 : Step self self
  have h := call
  clear call
  cases and <;> simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at h <;>
    dsimp only [run] at h

split_verifier_frameP connective_schemas 14
split_verifier_frameP connective_schemas 17
split_verifier_frameP connective_schemas 17
split_verifier_frameP connective_schemas 25
split_verifier_frameP connective_schemas 14

theorem connective_schemas {rows Δ} {self out : native.Verifier} {env1 : env.Environment} {l :
    native.Logic} {c : native.Closure} {and : Bool} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.connective_schemas self env1 l c and).eval
      (Twin.Body.Kernel.native.literals.Verifier.connective_schemas self env1 l c and).entry q = Result.ok
        ((res, out), rest)) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP connective_schemas

/-- The branch loop captures the verifier inputs and the slice, environment and context of each lookup. -/
private abbrev BranchInput :=
  core.array.iter.IntoIter Bool 2#usize × native.Verifier × native.Logic × native.Closure × Std.U32 ×
      Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 ×
      Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 ×
      Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Str × Slice scope_backend.PackedNode × Slice
      (Array Std.U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice
      scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice env.DeclMeta × env.Environment ×
      synthetic.Context × Slice scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice
      env.DeclMeta × env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array
      Std.U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice
      scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice env.DeclMeta × env.Environment ×
      synthetic.Context × Slice scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice
      env.DeclMeta × env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array
      Std.U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice
      scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice env.DeclMeta × env.Environment ×
      synthetic.Context × Slice scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice
      env.DeclMeta × env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array
      Std.U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice
      scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice env.DeclMeta × env.Environment ×
      synthetic.Context × Slice scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice
      env.DeclMeta × env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array
      Std.U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice
      scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice env.DeclMeta × env.Environment ×
      synthetic.Context × Slice scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice
      env.DeclMeta × env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array
      Std.U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice
      scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice env.DeclMeta × env.Environment ×
      synthetic.Context × Slice scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice
      env.DeclMeta × env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array
      Std.U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice
      scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice env.DeclMeta × env.Environment ×
      synthetic.Context × Slice scope_backend.PackedNode × Slice (Array Std.U32 2#usize) × Slice
      env.DeclMeta × env.Environment × synthetic.Context

private abbrev BranchOutput :=
  Sum native.Verifier ((Option Unit) × native.Verifier × (core.array.iter.IntoIter Bool 2#usize) × (core.array.iter.IntoIter Bool 2#usize → core.array.iter.IntoIter Bool 2#usize))

/- Use the closed loop body in the generated equation, before applying its packed argument. -/
open Lean Meta in
local elab "branch_bodies" : term => do
  let eq ← getConstInfo ``Twin.Body.Kernel.native.literals.Verifier.branch_schemas_loop.eq_body
  forallTelescope eq.type fun _ t => do
    let some (_, _, rhs) := t.eq? | throwError "expected a loop equation"
    unless rhs.isAppOfArity ``Body.mutual 7 do throwError "expected a mutual body"
    return rhs.getAppArgs[4]!

private def branchSpec (rows : U32 → Option env.Decl) (Δ : Ctx) (o : Option InputId)
    (_ : Unit) (p : BranchInput) (qc : Cursor pureSignature) (r : BranchOutput) (_ : Cursor pureSignature) : Prop :=
      VS rows Δ p.2.1 → AllReplies (LegalReply pureSessionProgram.closures o) qc →
      Live p.2.1 p.2.2.2.2.1 → Live p.2.1 p.2.2.2.2.2.1 → Live p.2.1 p.2.2.2.2.2.2.1 → Live p.2.1
        p.2.2.2.2.2.2.2.2.2.1 → Live p.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 → Live p.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 → Live p.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 →
        Live p.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 → Live p.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 → Live p.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 → Live p.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 → Live p.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 → Step p.2.1 (branchResult r).2 ∧
        ((branchResult r).1 = some () → VS rows Δ (branchResult r).2)

begin_verifier_frameP branch_iteration 7 :
  ∀ (rows : U32 → Option env.Decl) (Δ : Ctx) (o : Option InputId) (i : Unit) (p : BranchInput),
    MBodySpec (branchSpec rows Δ o) (branchSpec rows Δ o i p) (branch_bodies i p) =>
  intro rows Δ o _
    ⟨iter, self, l, c, list, char_, prop, boolean, pp, p, pb, beta, pr, r, pd, d, pt, t, pe, e, rt,
    dp, intro, ite, dite, np, tt, et, lhs0, call1, s, s1, s2, s3, e1, c1, s4, s5, s6, e2, c2, s7, s8, s9,
    e3, c3, s10, s11, s12, e4, c4, s13, s14, s15, e5, c5, s16, s17, s18, e6, c6, s19, s20, s21, e7, c7,
    s22, s23, s24, e8, c8, s25, s26, s27, e9, c9, s28, s29, s30, e10, c10, s31, s32, s33, e11, c11, s34,
    s35, s36, e12, c12, s37, s38, s39, e13, c13, s40, s41, s42, e14, c14, s43, s44, s45, e15, c15, s46,
    s47, s48, e16, c16, s49, s50, s51, e17, c17, s52, s53, s54, e18, c18, s55, s56, s57, e19, c19, s58,
    s59, s60, e20, c20, s61, s62, s63, e21, c21⟩ calls ih qc res rest h hv legal h_list h_char_ h_prop h_p
    h_r h_t h_e h_ite h_dite h_np h_tt h_et
  dsimp only at h hv h_list h_char_ h_prop h_p h_r h_t h_e h_ite h_dite h_np h_tt h_et ⊢
  have g0 := Step.refl hv
  guard_hyp ih : _
  guard_hyp legal : AllReplies (LegalReply pureSessionProgram.closures o) qc
  guard_hyp g0 : Step self self

split_verifier_frameP branch_iteration 5
split_verifier_frameP branch_iteration 8
split_verifier_frameP branch_iteration 12
split_verifier_frameP branch_iteration 6

private theorem branch_iteration :
    ∀ (rows : U32 → Option env.Decl) (Δ : Ctx) (o : Option InputId) (i : Unit) (p : BranchInput),
    MBodySpec (branchSpec rows Δ o) (branchSpec rows Δ o i p) (branch_bodies i p) := by
  finish_verifier_frameP branch_iteration

theorem branch_schemas_loop {rows Δ} {iter : core.array.iter.IntoIter Bool 2#usize} {self :
    native.Verifier} {l : native.Logic} {c : native.Closure} {list : Std.U32} {char_ : Std.U32} {prop :
    Std.U32} {boolean : Std.U32} {pp : Std.U32} {p : Std.U32} {pb : Std.U32} {beta : Std.U32} {pr :
    Std.U32} {r : Std.U32} {pd : Std.U32} {d : Std.U32} {pt : Std.U32} {t : Std.U32} {pe : Std.U32} {e :
    Std.U32} {rt : Std.U32} {dp : Std.U32} {intro : Std.U32} {ite : Std.U32} {dite : Std.U32} {np :
    Std.U32} {tt : Std.U32} {et : Std.U32} {lhs0 : Std.U32} {call1 : Std.U32} {s : Str} {s1 : Slice
    scope_backend.PackedNode} {s2 : Slice (Array Std.U32 2#usize)} {s3 : Slice env.DeclMeta} {e1 :
    env.Environment} {c1 : synthetic.Context} {s4 : Slice scope_backend.PackedNode} {s5 : Slice (Array
    Std.U32 2#usize)} {s6 : Slice env.DeclMeta} {e2 : env.Environment} {c2 : synthetic.Context} {s7 :
    Slice scope_backend.PackedNode} {s8 : Slice (Array Std.U32 2#usize)} {s9 : Slice env.DeclMeta} {e3 :
    env.Environment} {c3 : synthetic.Context} {s10 : Slice scope_backend.PackedNode} {s11 : Slice (Array
    Std.U32 2#usize)} {s12 : Slice env.DeclMeta} {e4 : env.Environment} {c4 : synthetic.Context} {s13 :
    Slice scope_backend.PackedNode} {s14 : Slice (Array Std.U32 2#usize)} {s15 : Slice env.DeclMeta} {e5 :
    env.Environment} {c5 : synthetic.Context} {s16 : Slice scope_backend.PackedNode} {s17 : Slice (Array
    Std.U32 2#usize)} {s18 : Slice env.DeclMeta} {e6 : env.Environment} {c6 : synthetic.Context} {s19 :
    Slice scope_backend.PackedNode} {s20 : Slice (Array Std.U32 2#usize)} {s21 : Slice env.DeclMeta} {e7 :
    env.Environment} {c7 : synthetic.Context} {s22 : Slice scope_backend.PackedNode} {s23 : Slice (Array
    Std.U32 2#usize)} {s24 : Slice env.DeclMeta} {e8 : env.Environment} {c8 : synthetic.Context} {s25 :
    Slice scope_backend.PackedNode} {s26 : Slice (Array Std.U32 2#usize)} {s27 : Slice env.DeclMeta} {e9 :
    env.Environment} {c9 : synthetic.Context} {s28 : Slice scope_backend.PackedNode} {s29 : Slice (Array
    Std.U32 2#usize)} {s30 : Slice env.DeclMeta} {e10 : env.Environment} {c10 : synthetic.Context} {s31 :
    Slice scope_backend.PackedNode} {s32 : Slice (Array Std.U32 2#usize)} {s33 : Slice env.DeclMeta} {e11
    : env.Environment} {c11 : synthetic.Context} {s34 : Slice scope_backend.PackedNode} {s35 : Slice
    (Array Std.U32 2#usize)} {s36 : Slice env.DeclMeta} {e12 : env.Environment} {c12 : synthetic.Context}
    {s37 : Slice scope_backend.PackedNode} {s38 : Slice (Array Std.U32 2#usize)} {s39 : Slice
    env.DeclMeta} {e13 : env.Environment} {c13 : synthetic.Context} {s40 : Slice scope_backend.PackedNode}
    {s41 : Slice (Array Std.U32 2#usize)} {s42 : Slice env.DeclMeta} {e14 : env.Environment} {c14 :
    synthetic.Context} {s43 : Slice scope_backend.PackedNode} {s44 : Slice (Array Std.U32 2#usize)} {s45 :
    Slice env.DeclMeta} {e15 : env.Environment} {c15 : synthetic.Context} {s46 : Slice
    scope_backend.PackedNode} {s47 : Slice (Array Std.U32 2#usize)} {s48 : Slice env.DeclMeta} {e16 :
    env.Environment} {c16 : synthetic.Context} {s49 : Slice scope_backend.PackedNode} {s50 : Slice (Array
    Std.U32 2#usize)} {s51 : Slice env.DeclMeta} {e17 : env.Environment} {c17 : synthetic.Context} {s52 :
    Slice scope_backend.PackedNode} {s53 : Slice (Array Std.U32 2#usize)} {s54 : Slice env.DeclMeta} {e18
    : env.Environment} {c18 : synthetic.Context} {s55 : Slice scope_backend.PackedNode} {s56 : Slice
    (Array Std.U32 2#usize)} {s57 : Slice env.DeclMeta} {e19 : env.Environment} {c19 : synthetic.Context}
    {s58 : Slice scope_backend.PackedNode} {s59 : Slice (Array Std.U32 2#usize)} {s60 : Slice
    env.DeclMeta} {e20 : env.Environment} {c20 : synthetic.Context} {s61 : Slice scope_backend.PackedNode}
    {s62 : Slice (Array Std.U32 2#usize)} {s63 : Slice env.DeclMeta} {e21 : env.Environment} {c21 :
    synthetic.Context} {res : Sum native.Verifier ((Option Unit) × native.Verifier ×
    (core.array.iter.IntoIter Bool 2#usize) × (core.array.iter.IntoIter Bool 2#usize →
    core.array.iter.IntoIter Bool 2#usize))}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.branch_schemas_loop iter self l c list char_ prop
      boolean pp p pb beta pr r pd d pt t pe e rt dp intro ite dite np tt et lhs0 call1 s s1 s2 s3 e1 c1
      s4 s5 s6 e2 c2 s7 s8 s9 e3 c3 s10 s11 s12 e4 c4 s13 s14 s15 e5 c5 s16 s17 s18 e6 c6 s19 s20 s21 e7
      c7 s22 s23 s24 e8 c8 s25 s26 s27 e9 c9 s28 s29 s30 e10 c10 s31 s32 s33 e11 c11 s34 s35 s36 e12 c12
      s37 s38 s39 e13 c13 s40 s41 s42 e14 c14 s43 s44 s45 e15 c15 s46 s47 s48 e16 c16 s49 s50 s51 e17 c17
      s52 s53 s54 e18 c18 s55 s56 s57 e19 c19 s58 s59 s60 e20 c20 s61 s62 s63 e21 c21).eval
      (Twin.Body.Kernel.native.literals.Verifier.branch_schemas_loop iter self l c list char_ prop boolean pp p
        pb beta pr r pd d pt t pe e rt dp intro ite dite np tt et lhs0 call1 s s1 s2 s3 e1 c1 s4 s5 s6 e2
        c2 s7 s8 s9 e3 c3 s10 s11 s12 e4 c4 s13 s14 s15 e5 c5 s16 s17 s18 e6 c6 s19 s20 s21 e7 c7 s22 s23
        s24 e8 c8 s25 s26 s27 e9 c9 s28 s29 s30 e10 c10 s31 s32 s33 e11 c11 s34 s35 s36 e12 c12 s37 s38
        s39 e13 c13 s40 s41 s42 e14 c14 s43 s44 s45 e15 c15 s46 s47 s48 e16 c16 s49 s50 s51 e17 c17 s52
        s53 s54 e18 c18 s55 s56 s57 e19 c19 s58 s59 s60 e20 c20 s61 s62 s63 e21 c21).entry q = Result.ok
        (res, rest))
    (h_list : Live self list := by vlive)
    (h_char_ : Live self char_ := by vlive)
    (h_prop : Live self prop := by vlive)
    (h_p : Live self p := by vlive)
    (h_r : Live self r := by vlive)
    (h_t : Live self t := by vlive)
    (h_e : Live self e := by vlive)
    (h_ite : Live self ite := by vlive)
    (h_dite : Live self dite := by vlive)
    (h_np : Live self np := by vlive)
    (h_tt : Live self tt := by vlive)
    (h_et : Live self et := by vlive) :
    Step self (branchResult res).2 ∧ ((branchResult res).1 = some () → VS rows Δ (branchResult res).2) := by
  rw [Twin.Body.Kernel.native.literals.Verifier.branch_schemas_loop.eq_body] at call
  exact Body.mutual_spec (spec := branchSpec rows Δ o)
    _ (branch_iteration rows Δ o) () _ q res rest call hv legal h_list h_char_ h_prop h_p h_r h_t h_e h_ite h_dite h_np h_tt h_et

begin_verifier_frameP branch_schemas 22 :
  ∀ {rows Δ} {self out : native.Verifier} {l : native.Logic} {c : native.Closure} {list
    : Std.U32} {char_ : Std.U32} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.native.literals.Verifier.branch_schemas self l c list char_).eval
      (Twin.Body.Kernel.native.literals.Verifier.branch_schemas self l c list char_).entry q = Result.ok ((res,
        out), rest) →
    Live self list →
    Live self char_ →
    Step self out ∧ (res = some () → VS rows Δ out) =>
  intro rows Δ self out l c list char_ res o q rest hv legal call h_list h_char_
  vstartP Twin.Body.Kernel.native.literals.Verifier.branch_schemas.eq_body

theorem branch_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {c : native.Closure} {list
    : Std.U32} {char_ : Std.U32} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.branch_schemas self l c list char_).eval
      (Twin.Body.Kernel.native.literals.Verifier.branch_schemas self l c list char_).entry q = Result.ok ((res,
        out), rest))
    (h_list : Live self list := by vlive)
    (h_char_ : Live self char_ := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP branch_schemas

begin_verifier_frameP string_list_schemas 16 :
  ∀ {rows Δ} {self out : native.Verifier} {k : nbe.Known} {c : native.Closure} {b
    : native.literals.Bytes} {bytes : Std.U32} {char_ : Std.U32} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self →
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.native.literals.Verifier.string_list_schemas self k c b bytes char_).eval
      (Twin.Body.Kernel.native.literals.Verifier.string_list_schemas self k c b bytes char_).entry q = Result.ok
        ((res, out), rest) →
    Live self b.byte →
    Live self b.cons →
    Live self b.list →
    Live self b.nil →
    Live self b.array →
    Live self b.mk →
    Live self bytes →
    Live self char_ →
    Step self out ∧ (res = some () → VS rows Δ out) =>
  intro rows Δ self out k c b bytes char_ res o q rest hv legal call h_b_byte h_b_cons h_b_list h_b_nil
    h_b_array h_b_mk h_bytes h_char_
  vstartP Twin.Body.Kernel.native.literals.Verifier.string_list_schemas.eq_body

split_verifier_frameP string_list_schemas 18
split_verifier_frameP string_list_schemas 16
split_verifier_frameP string_list_schemas 23

theorem string_list_schemas {rows Δ} {self out : native.Verifier} {k : nbe.Known} {c : native.Closure} {b
    : native.literals.Bytes} {bytes : Std.U32} {char_ : Std.U32} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.string_list_schemas self k c b bytes char_).eval
      (Twin.Body.Kernel.native.literals.Verifier.string_list_schemas self k c b bytes char_).entry q = Result.ok
        ((res, out), rest))
    (h_b_byte : Live self b.byte := by vlive)
    (h_b_cons : Live self b.cons := by vlive)
    (h_b_list : Live self b.list := by vlive)
    (h_b_nil : Live self b.nil := by vlive)
    (h_b_array : Live self b.array := by vlive)
    (h_b_mk : Live self b.mk := by vlive)
    (h_bytes : Live self bytes := by vlive)
    (h_char_ : Live self char_ := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP string_list_schemas

theorem string_schemas {rows Δ} {self out : native.Verifier} {env1 : env.Environment} {k : nbe.Known} {c :
    native.Closure} {res : Option Unit}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.literals.Verifier.string_schemas self env1 k c).eval
      (Twin.Body.Kernel.native.literals.Verifier.string_schemas self env1 k c).entry q = Result.ok ((res, out),
        rest)) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.literals.Verifier.string_schemas.eq_body
  vrunP

end Layered.Check.VFP

namespace Layered.Check

/-- The verifier engine state built by `Twin.Body.Kernel.nbe.Engine.without_native`,
keeping the runtime budget and resolving spellings as in the caller, with all bodies available for verification. -/
theorem verifier_state_newP {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {hb : U64} {depth : U32} {en : nbe.Engine} {rows : U32 → Option env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels)
    (inst : InstOK t) (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolutions : KnownResolutions ev ctx kn)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.without_native t ev { ctx with «opaque» := none } hb depth).eval
      (Twin.Body.Kernel.nbe.Engine.without_native t ev { ctx with «opaque» := none } hb depth).entry q = Result.ok (en, rest)) :
    ∃ G Δ, VerifierState rows G Δ en ∧ Δ.params = [] ∧ Δ.unsafe_ = false ∧ Δ.partial_ = false ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ en.t = t ∧ en.env = ev ∧ en.context = { ctx with «opaque» := none } ∧ en.known = kn := by
  have source := engine_without_native_normalized_src envOK.nameMapFlat legal run
  obtain ⟨G, Δ, st, hp, hu, hpa, hdep, hctx0, het, heenv, hect, hkn⟩ :=
    verifier_state_new store levels inst
      (show EnvOK t ev { ctx with «opaque» := none } rows from { envOK with reservedNamed := envOK.reservedNamed })
      known resolutions source
  refine ⟨G, Δ, ⟨st.inv.with_budget en.budget, st.store, st.levels, st.inst, st.envOK, st.known,
    st.declMeta, st.noNodes, st.noLocals⟩, hp, hu, hpa, hdep, hctx0, het, heenv, hect, hkn⟩

/-- A returning terminal verifier check (`VerifyTailAny`, either verdict) preserves the entry
term store's cells, level values, packing, and free bounds after rewind. -/
theorem verifier_op_step_frameP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {kn : nbe.Known} {n : U32} {spelling : String} {op : Option native.Op} {slots : nbe.Known}
    {closure : native.Closure} {verdict : Option Unit}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = .ok kn)
    (resolved : KnownResolutions ev ctx kn)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (tail : VerifyTailAny t ev ctx n spelling op slots closure verdict out q rest) :
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
      TermArenasEq out.scope t.scope ∧ arenaVals out.u.levels = arenaVals t.u.levels ∧
      PackingKeep t out ∧ out.scope.free_bounds = t.scope.free_bounds := by
  obtain ⟨nat, zero, succ, mark, blank, hb, en, one, built, boolean, checked, rewindTerms,
    beforeEngine, afterEngine, afterOne, afterBool, afterOp,
    _, _, _, hcp, _, hdefRun, henRun, hsuccRun, hboolRun, hopRun, hparts, hrwRun⟩ := tail
  obtain ⟨_, cut1⟩ := body_prefix _ _ hdefRun
  have legal2 := allReplies_suffix (cut1 ▸ legal)
  obtain ⟨_, cut2⟩ := body_prefix _ _ henRun
  have legal3 := allReplies_suffix (cut2 ▸ legal2)
  obtain ⟨_, cut3⟩ := body_prefix _ _ hsuccRun
  have legal4 := allReplies_suffix (cut3 ▸ legal3)
  obtain ⟨_, cut4⟩ := body_prefix _ _ hboolRun
  have legal5 := allReplies_suffix (cut4 ▸ legal4)
  obtain ⟨_, cut5⟩ := hopRun.prefix
  have legal6 := allReplies_suffix (cut5 ▸ legal5)
  obtain ⟨G, Δ, st, -, -, -, -, -, het, heenv, -, -⟩ :=
    verifier_state_newP store levels inst envOK known resolved legal2 henRun
  obtain ⟨st1, ext1, -, -, -, hMap1, -⟩ := verifier_oneP st legal3 hsuccRun
  have hvs : VS rows Δ ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ := ⟨G, st1⟩
  have henvAt : EnvAt rows ev ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ := by
    have h1 : EnvOK built en.env en.context rows := st1.envOK
    rw [heenv] at h1
    exact ⟨en.context, h1⟩
  have step : Step ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩ checked := by
    cases op with
    | some arith => exact (VFP.op hvs legal5 hopRun henvAt).1
    | none =>
      rcases hopRun with ⟨_, call⟩ | ⟨_, _, _, call⟩
      · exact (VFP.string_schemas hvs legal5 call).1
      · exact (VFP.byte_schemas hvs legal5 call).1
  rw [het] at ext1 hMap1
  have ext : TermsPrivExt t checked.en.t := ext1.trans step.ext
  have hMap : checked.en.t.u.map.base.flat = t.u.map.base.flat :=
    (step.map arcGetMutLaw).trans hMap1
  obtain ⟨_, hpartsEq⟩ := hparts
  unfold nbe.Engine.into_parts at hpartsEq
  have hrewEq : rewindTerms = checked.en.t := (Prod.mk.inj (Result.ok_injective hpartsEq)).1.symm
  subst hrewEq
  exact verifier_rewind_frameP store levels inst hcp ext hMap legal6 hrwRun

end Layered.Check
