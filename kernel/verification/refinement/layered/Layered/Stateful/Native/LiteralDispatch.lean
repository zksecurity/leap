import Layered.Check.InternName
import Layered.Stateful.Native.ByteVerifier
import Layered.Check.VerifierCalls

/-! The selected schema call and its byte equations. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Host Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Check
open Model.Native

namespace Layered.Stateful.Native

private theorem eq_text {a b : String} (ha : a.toByteArray.size ≤ U32.max)
    (hb : b.toByteArray.size ≤ U32.max) :
    alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq a (toStr b) = .ok (decide (a = b)) := by
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq alloc.string.String.Insts.CoreCmpPartialEqStr.eq
  rw [strOfString_toStr ha, bind_ok]
  simp only [toStr_eq_iff ha hb]

variable {v w : native.Verifier} {ev : env.Environment} {n : U32}
  {closure : native.Closure} {q rest : Cursor pureSignature} {k : nbe.Known}

theorem string_dispatch
    (dispatch : VerifyDispatch v ev n "String.ofList" none k closure q (some (), w) rest) :
    let body := Twin.Body.Kernel.native.literals.Verifier.string_schemas v ev k closure
    body.eval body.entry q = .ok ((some (), w), rest) := by
  rcases dispatch with ⟨_, run⟩ | ⟨bad, _⟩
  · exact run
  · rw [eq_text (lit_fits _ (by decide)) (lit_fits _ (by decide))] at bad
    cases Result.ok_injective bad

def byteSelector (size : Bool) : String :=
  if size then "ByteArray.size" else "ByteArray.getAsNat!"

theorem byte_dispatch {size : Bool}
    (dispatch : VerifyDispatch v ev n (byteSelector size) none k closure q (some (), w) rest) :
    let body := Twin.Body.Kernel.native.literals.Verifier.byte_schemas v k n closure size
    body.eval body.entry q = .ok ((some (), w), rest) := by
  have fits : (byteSelector size).toByteArray.size ≤ U32.max := by
    cases size <;> apply lit_fits <;> decide
  rcases dispatch with ⟨bad, _⟩ | ⟨_, chosen, eq, run⟩
  · rw [eq_text fits (lit_fits _ (by decide)), decide_eq_false (by cases size <;> decide)] at bad
    cases Result.ok_injective bad
  · rw [eq_text fits (lit_fits _ (by decide)),
      show decide (byteSelector size = "ByteArray.size") = size by cases size <;> decide] at eq
    cases Result.ok_injective eq
    exact run

theorem byte_dispatch_equations {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {o : Option InputId} {size : Bool} {f : Expr L.ζ 0 0}
    (st : VState G Δ v) (world : VWorld v S g K L P Bl)
    (nat : v.en.known.nat = some v.nat) (succ : v.en.known.nat_succ = some v.succ)
    (schema : (maskedNatFree v S).ByteArrayTypeSchema)
    (foot : CFootprint (maskedNatFree v S) g K n) (kept : S n = false)
    (head : DenotesHead L n 0 f) (next : v.next.val + 3 < 2 ^ 32)
    (dep : size = false → ∃ m h, native.Closure.get closure (toStr "Nat.mod") = .ok (some m) ∧
      CFootprint (maskedNatFree v S) g K m ∧ S m = false ∧
      DenotesHead L m 0 h ∧ VerifiedClosed P Bl .mod h)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (dispatch : VerifyDispatch v ev n (byteSelector size) none v.en.known closure q (some (), w) rest) :
    ByteVerified L P size f :=
  verifier_byte_equations st world nat succ schema foot kept head next dep legal (byte_dispatch dispatch)

end Layered.Stateful.Native
