import Layered.Stateful.Native.LiteralInit
import Layered.Stateful.Native.LiteralSchema
import Layered.Stateful.Native.LiteralDispatch
import Layered.Stateful.Native.LiteralFootprint
import Layered.Stateful.Native.Visibility

/-! Byte equations at the origin of a successful verifier run. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check
open Model.Native

namespace Layered.Stateful.Native

variable {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {k kw : nbe.Known}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}

def ArithmeticReceipts (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (kw : nbe.Known) (S : U32 → Bool) (g : GenContextC) (K : U32 → Prop)
    (L : LogicalWorld) (P : Peano L.E) (Bl : Option (Bools L.E)) : Prop :=
  ∀ m op, NativeMatch t ev ctx m → opOfSpelling ev m op → S m = false →
    CFootprint (maskWorld (natFreeWorld t ev kw) S) g K m →
    ∃ f : Expr L.ζ 0 0, DenotesHead L m 0 f ∧ VerifiedClosed P Bl (opToNatBinOp op) f

theorem LiteralWorld.byteClean {v : native.Verifier}
    (h : LiteralWorld t ev ctx k kw S g K L P Bl)
    (bytes : ByteArrayKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (key : v.en.known = k) : ByteArrayKnownClean (maskedNatFree v S) S := by
  obtain ⟨ba, ar, am, ui, ofn, li, ni, co⟩ := bytes
  have ext : KnownExtends v.en.known kw := key.symm ▸ h.ext
  exact ⟨fun i e => ba i (ext.byte_array i e), fun i e => ar i (ext.array i e),
    fun i e => am i (ext.array_mk i e), fun i e => ui i (ext.uint8 i e),
    fun i e => ofn i (ext.uint8_of_nat i e), fun i e => li i (ext.list i e),
    fun i e => ni i (ext.list_nil i e), fun i e => co i (ext.list_cons i e)⟩

private theorem get_mod {n closure deps q rest}
    (selected : LiteralVerifierSelection t ev k n (toStr (byteSelector false)) closure deps q rest) :
    native.Op.Mod ∈ deps.val := by
  rcases selected with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, _, _, _, _, _, list⟩
  · exact absurd ((toStr_eq_iff (lit_fits _ (by decide)) (lit_fits _ (by decide))).mp bad) (by decide)
  · exact absurd ((toStr_eq_iff (lit_fits _ (by decide)) (lit_fits _ (by decide))).mp bad) (by decide)
  · rw [list]; exact List.mem_cons_self ..

/-- Size uses the selected package alone. Indexing uses the modulus read from
the selected closure and the arithmetic interpretation of that receipt. -/
theorem LiteralWorld.byteRun {n : U32} {size : Bool} {f : Expr L.ζ 0 0}
    {vs after : NativeVerdicts} {owner : Option InputId} {q : Cursor pureSignature}
    (h : LiteralWorld t ev ctx k kw S g K L P Bl)
    (bytes : ByteArrayKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (arith : ArithmeticReceipts t ev ctx kw S g K L P Bl)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (verified : NativeVerifierRun t ev ctx vs n out after owner q)
    (spelling : native.spelling ev n = .ok (byteSelector size))
    (foot : CFootprint (maskWorld (natFreeWorld t ev kw) S) g K n)
    (kept : S n = false) (head : DenotesHead L n 0 f) : ByteVerified L P size f := by
  obtain ⟨rows, envOK⟩ := h.phys.envOK
  have literal : native.Op.of (toStr (byteSelector size)) = .ok none := by
    cases size
    · exact byteGet_not_nat
    · exact byteSize_not_nat
  obtain ⟨closure, deps, start, next, terms, cursor, legal, selected, receipts, post, legalTail, tail⟩ :=
    literal_verifier_tail h.phys.storeOK h.phys.levelsWF h.phys.instOK envOK
      h.phys.nameKeysFlat h.known h.phys.knownRes closed prior verified spelling literal
  obtain ⟨v, w, G, Δ, pos, stop, st, world, envEq, key, nat, succ, zero, nodes, ext, legalOp, dispatch⟩ :=
    h.init post legalTail tail
  have schema := selected_byte_schema (v := v) (ctx := ctx) (rows := rows)
    h.phys.storeOK h.phys.levelsWF (envEq.symm ▸ envOK) legal
    (envEq.symm ▸ key.symm ▸ selected) nodes ext world (h.byteClean bytes key)
  have carry : ∀ {i}, CFootprint (maskWorld (natFreeWorld t ev kw) S) g K i →
      CFootprint (maskedNatFree v S) g K i :=
    cfootprint_of_node_decl_eq (by funext i; exact congrFun nodes i.val)
      (by funext i; dsimp only [maskedNatFree, maskWorld, natFreeWorld]; rw [envEq])
  refine byte_dispatch_equations (L := withTermsLevels L v.en.t) (size := size)
    st world (key.symm ▸ nat) (key.symm ▸ succ) schema (carry foot) kept head
    (by rw [zero]; decide) ?_ legalOp (key.symm ▸ dispatch)
  rintro rfl
  have notString : toStr (byteSelector false) ≠ toStr "String.ofList" := by
    rw [Ne, toStr_eq_iff (lit_fits _ (by decide)) (lit_fits _ (by decide))]; decide
  obtain ⟨text, m, spell, read, receipt, op, km, fm⟩ :=
    literal_dependency_footprint h.phys h.ext h.sub h.agree bytes
      (fun bad => absurd bad notString) legal selected receipts .Mod (get_mod selected)
  have eq : text = toStr "Nat.mod" := Result.ok_injective spell.symm
  obtain ⟨a, den, proof⟩ := arith m .Mod receipt op km fm
  exact ⟨m, a, eq ▸ read, carry fm, km, den, proof⟩

end Layered.Stateful.Native
