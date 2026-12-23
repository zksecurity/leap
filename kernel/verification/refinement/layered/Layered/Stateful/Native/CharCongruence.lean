import Layered.Stateful.Native.DecideFuel

/-! Arithmetic checks at the start of the character verifier. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Model.Native

namespace Layered.Stateful.Native

variable {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)} {G : Ghost}
  {Δ : Layered.Nbe.Ctx} {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {o : Option InputId} {q rest : Cursor pureSignature}
  {ev : env.Environment} {k : nbe.Known} {c : native.Closure} {b : native.literals.Bytes}
  {ch nat : U32} {self out : native.Verifier}

/-- A successful character check from the indicated position in the arithmetic
iterator. Both return tags are consumed by the same outer match. -/
def CharLoop (self : native.Verifier) (ev : env.Environment) (k : nbe.Known)
    (c : native.Closure) (b : native.literals.Bytes) (ch nat : U32)
    (ops : Array U32 3#usize) (todo : List U32) (q rest : Cursor pureSignature)
    (out : native.Verifier) : Prop :=
  let body := Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0 ⟨todo⟩ self ev k c b ch nat ops
  ∃ result, body.eval body.entry q = .ok (result, rest) ∧ Sum.elim id id result = (some (), out)

def CharCongruence {ζ : Sigs} {E : Env ζ} (P : Peano E) (f : Expr ζ 0 0) : Prop :=
  ClosedCheck E (tele2 P.N P.N) P.N (ap₂ (w f) (v 0) (v 1)) (ap₂ (w f) (v 0) (v 1))

private theorem charLoopStep {op : U32} {f : Expr L.ζ 0 0} {ops : Array U32 3#usize}
    {todo : List U32} (st : VState G Δ self) (world : VWorld self drop g K L P Bl)
    (foot : CFootprint (maskedNatFree self drop) g K op) (kept : drop op = false)
    (head : DenotesHead L op 0 f) (ty : VRead L self drop g K List.nil .nil nat P.nat)
    (bound : self.next.val + 2 < 2 ^ 32) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : CharLoop self ev k c b ch nat ops (op :: todo) q rest out) :
    ∃ G' mid cursor, VState G' Δ mid ∧ VExt self mid ∧ mid.next.val = self.next.val + 2 ∧
      CharCongruence P f ∧ AllReplies (LegalReply pureClosures o) cursor ∧
      CharLoop mid ev k c b ch nat ops todo cursor rest out := by
  obtain ⟨result, step, done⟩ := run
  rw [Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0.eq_body] at step
  obtain ⟨_, recur, step⟩ := Body.mutual_local_run _ step
  obtain ⟨_, next, step⟩ := mbody_bind_lift_ok step
  change Result.ok (some op, (⟨todo⟩ : core.array.iter.IntoIter U32 3#usize)) = _ at next
  cases Result.ok_injective next
  obtain ⟨⟨res, mid⟩, cursor, call, legal', step⟩ := mbody_bind_legal legal step
  cases res with
  | none =>
    obtain ⟨bad, _⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective bad
    cases done
  | some _ =>
    obtain ⟨G', st', ext, count, check⟩ := congruence_closedCheckP st world foot kept head ty bound legal call
    have again := recur () _ _ _ _ (MBody.evalWith_call_ok step)
    rw [← Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0.eq_body] at again
    exact ⟨G', mid, cursor, st', ext, count, check, legal', result, again, done⟩

/-- The three closure lookups determine both the congruence checks and the
array passed to every byte builder. Each check allocates two holes. -/
theorem charCongruences {add div mod : U32} {a d m : Expr L.ζ 0 0}
    (st : VState G Δ self) (world : VWorld self drop g K L P Bl)
    (closure : ClosureInFootprint self drop g K c)
    (ga : c.get (toStr "Nat.add") = .ok (some add)) (ha : DenotesHead L add 0 a)
    (gd : c.get (toStr "Nat.div") = .ok (some div)) (hd : DenotesHead L div 0 d)
    (gm : c.get (toStr "Nat.mod") = .ok (some mod)) (hm : DenotesHead L mod 0 m)
    (bound : self.next.val + 6 < 2 ^ 32) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.char_schemas self ev k c b ch
           body.eval body.entry q = .ok ((some (), out), rest)) :
    ∃ G' mid nat cursor, VState G' Δ mid ∧ VExt self mid ∧ mid.next.val = self.next.val + 6 ∧
      VRead L mid drop g K List.nil .nil nat P.nat ∧
      CharCongruence P a ∧ CharCongruence P d ∧ CharCongruence P m ∧
      AllReplies (LegalReply pureClosures o) cursor ∧
      CharLoop mid ev k c b ch nat (Array.make 3#usize ([add, div, mod]) rfl) List.nil cursor rest out := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.literals.Verifier.char_schemas.eq_body] at run
  obtain ⟨⟨ty, v1⟩, q1, call, l1, run⟩ := body_bind_legal legal run
  obtain ⟨st1, e1, n1, r1⟩ := v_natP (ps := []) (Γ := .nil) st world ⟨by simp, by simp⟩ legal call
  obtain ⟨_, found, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (ga.symm.trans found)
  obtain ⟨_, found, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (gd.symm.trans found)
  obtain ⟨_, found, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (gm.symm.trans found)
  obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
  change Result.ok (⟨[add, div, mod]⟩ : core.array.iter.IntoIter U32 3#usize) = _ at iter
  cases Result.ok_injective iter
  obtain ⟨res, _, loop, _, fin⟩ := body_bind_legal l1 run
  obtain ⟨resultEq, rfl⟩ := body_lift_ok fin
  have start : CharLoop v1 ev k c b ch ty (Array.make 3#usize ([add, div, mod]) rfl)
      ([add, div, mod]) q1 rest out := by
    refine ⟨res, loop, ?_⟩
    cases res <;> exact Result.ok_injective resultEq
  obtain ⟨fa, ka⟩ := closure _ _ ga
  obtain ⟨fd, kd⟩ := closure _ _ gd
  obtain ⟨fm, km⟩ := closure _ _ gm
  obtain ⟨_, _, _, st2, e2, n2, ca, l2, run2⟩ := charLoopStep st1 (st.vworld_mono world e1)
    (cfootprint_of_vext fa e1) ka ha r1 (by rw [n1]; omega) l1 start
  have x2 := e1.trans e2
  obtain ⟨_, _, _, st3, e3, n3, cd, l3, run3⟩ := charLoopStep st2 (st.vworld_mono world x2)
    (cfootprint_of_vext fd x2) kd hd (r1.mono e2) (by rw [n2, n1]; omega) l2 run2
  have x3 := x2.trans e3
  obtain ⟨_, _, _, st4, e4, n4, cm, l4, run4⟩ := charLoopStep st3 (st.vworld_mono world x3)
    (cfootprint_of_vext fm x3) km hm (r1.mono (e2.trans e3)) (by rw [n3, n2, n1]; omega) l3 run3
  exact ⟨_, _, ty, _, st4, x3.trans e4, by rw [n4, n3, n2, n1],
    r1.mono ((e2.trans e3).trans e4), ca, cd, cm, l4, run4⟩

end Layered.Stateful.Native
