import Layered.Stateful.Native.LiteralFootprint

/-! Arithmetic equations for the four operations selected by the string verifier. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check
open Model.Native

namespace Layered.Stateful.Native

variable {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {k kw : nbe.Known}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}

/-- The lookup, head and equation all refer to the same declaration. -/
def ClosureEquation (L : LogicalWorld) (c : native.Closure) (depName : Str)
    (eqn : Expr L.ζ 0 0 → Prop) : Prop :=
  ∃ m f, c.get depName = .ok (some m) ∧ DenotesHead L m 0 f ∧ eqn f

structure StringArithmetic (L : LogicalWorld) (P : Peano L.E) (B : Bools L.E)
    (c : native.Closure) : Prop where
  ble : ClosureEquation L c (toStr "Nat.ble") (fun f => BoolEq P B f (fun a b => decide (a ≤ b)))
  add : ClosureEquation L c (toStr "Nat.add") (fun f => NatEq P f Nat.add)
  div : ClosureEquation L c (toStr "Nat.div") (fun f => NatEq P f Nat.div)
  mod : ClosureEquation L c (toStr "Nat.mod") (fun f => NatEq P f Nat.mod)

/-- All helpers come from the selected roots. Only the arithmetic operations
need native receipts, including the comparison that identifies the Bool heads. -/
theorem LiteralWorld.stringDependencies {n : U32} {c : native.Closure} {deps : Slice native.Op}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (h : LiteralWorld t ev ctx k kw S g K L P Bl)
    (clean : StringKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (arith : ArithmeticReceipts t ev ctx kw S g K L P Bl)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (selected : LiteralVerifierSelection t ev k n (toStr "String.ofList") (some c) deps q rest)
    (receipts : DependencyReceipts t ev ctx c deps.val) :
    (∀ depName m, c.get depName = .ok (some m) →
      CFootprint (maskWorld (natFreeWorld t ev kw) S) g K m ∧ S m = false) ∧
    ∃ B, Bl = some B ∧ StringArithmetic L P B c := by
  have list : deps.val = [.Ble, .Add, .Div, .Mod] := by
    rcases selected with ⟨_, _, _, _, _, _, _, _, _, eq⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
    · exact eq
    · exact absurd ((toStr_eq_iff (lit_fits _ (by decide)) (lit_fits _ (by decide))).mp bad) (by decide)
    · exact absurd ((toStr_eq_iff (lit_fits _ (by decide)) (lit_fits _ (by decide))).mp bad) (by decide)
  have bytes := clean.2.2.2.2
  constructor
  · intro depName m read
    obtain ⟨km, fm, _⟩ := literal_closure_footprint h.phys h.ext h.sub h.agree bytes
      (fun _ => clean) legal selected (by rw [list]; nofun) depName m read
    exact ⟨fm, km⟩
  have equation (op : native.Op) (depName : Str) (spell : op.spelling = .ok depName)
      (member : op ∈ deps.val) :
      ClosureEquation L c depName (OpEq P Bl (opToNatBinOp op)) := by
    obtain ⟨text, m, found, read, receipt, actual, km, fm⟩ :=
      literal_dependency_footprint h.phys h.ext h.sub h.agree bytes (fun _ => clean)
        legal selected receipts op member
    have eq := Result.ok_injective (found.symm.trans spell)
    obtain ⟨f, den, proof⟩ := arith m op receipt actual km fm
    exact ⟨m, f, eq ▸ read, den, verified_eq (verified_of_closed L.hE proof)⟩
  obtain ⟨m, f, read, den, compare⟩ :=
    equation .Ble (toStr "Nat.ble") rfl (by rw [list]; exact List.mem_cons_self ..)
  change ∃ B, Bl = some B ∧ BoolEq P B f (fun a b => decide (a ≤ b)) at compare
  obtain ⟨B, bools, ble⟩ := compare
  refine ⟨B, bools, ⟨⟨m, f, read, den, ble⟩, ?_, ?_, ?_⟩⟩
  · exact equation .Add (toStr "Nat.add") rfl (by rw [list]; simp)
  · exact equation .Div (toStr "Nat.div") rfl (by rw [list]; simp)
  · exact equation .Mod (toStr "Nat.mod") rfl (by rw [list]; simp)

end Layered.Stateful.Native
