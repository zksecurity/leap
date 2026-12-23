import Layered.Check.ByteRows
import Layered.Nbe.KnownTransportLit
import Layered.Stateful.Native.Bytes

/-! Connect the canonical byte package to the slots read by the native verifier. -/

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

variable {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
  {o : Option InputId} {q rest : Cursor pureSignature}

private theorem litC_of_head {kn : nbe.Known} {sp : Lean.Name} {slot : Option U32}
    {n : U32} {d : DeclInfo} {e : Expr L.ζ 0 0}
    (agree : WorldAgreesC (maskedNatFreeAt v S_drop kn) g K₀ (withTerms L v.en.t))
    (fixed : sp ∈ fixedSpellings) (slotName : slot = g.resolve sp) (atSlot : slot = some n)
    (row : (maskedNatFreeAt v S_drop kn).decl n = some d) (safe : d.Safe)
    (head : DenotesHead L n 0 e) : litC L.E L.B sp List.nil = some e := by
  obtain ⟨occ, res, support⟩ := Layered.Nbe.Sound.resolve_known_safe agree fixed slotName atSlot row safe
  obtain ⟨occ', rc, res', coord, read⟩ := head
  change L.B.resolve n = some occ at res
  change L.B.support sp = some occ at support
  obtain rfl := Option.some.inj (res.symm.trans res')
  simp [litC, support, coord]
  exact read

/-- The selected package determines the seven slots at the verifier's own known table,
even when agreement uses a table extended by later declarations. -/
theorem VWorld.byteSlots (world : VWorld v S_drop g K₀ L P Bl)
    (nat : v.en.known.nat = some v.nat) (succ : v.en.known.nat_succ = some v.succ)
    (schema : (maskedNatFree v S_drop).ByteArrayTypeSchema) :
    ∃ B : Layered.Check.ByteTerms L.E, B.P = P ∧ Layered.Check.ByteHeads L.B B ∧
      ByteSlots v S_drop g K₀ L B v.en.known ∧
      ∃ bytes, litC L.E L.B `ByteArray List.nil = some bytes ∧ B.Packing bytes := by
  obtain ⟨kn, ext, _, _, agree⟩ := world.world
  have original := schema
  obtain ⟨na, ze, su, li, ni, co, ui, ofn, ar, am, ba, bm,
    _, _, _, _, _, _, _, _, _, _, _, _,
    hn, dn, sn, hz, _, _, hs, ds, ss, hl, _, _, hi, _, _, hc, _, _,
    hu, _, _, ho, _, _, ha, _, _, hm, _, _, hb, _, _, hk, _⟩ := schema
  have same {a b : Option U32} {n : U32} (found : a = some n)
      (extend : ∀ i, a = some i → b = some i) : b = a := (extend n found).trans found.symm
  have sch : (maskedNatFreeAt v S_drop kn).ByteArrayTypeSchema :=
    Layered.Nbe.ByteArrayTypeSchema.known (k' := kn)
      (same hn ext.nat) (same hz ext.nat_zero) ext.nat_succ
      (same hl ext.list) (same hi ext.list_nil) (same hc ext.list_cons)
      (same hu ext.uint8) (same ho ext.uint8_of_nat) (same ha ext.array) (same hm ext.array_mk)
      (same hb ext.byte_array) (same hk ext.byte_array_mk) original
  obtain rfl := Option.some.inj (hn.symm.trans nat)
  obtain rfl := Option.some.inj (hs.symm.trans succ)
  have readN := litC_of_head (L := L) agree (by decide) agree.knownMatch.nat
    (ext.nat _ nat) dn sn world.peano.nat
  have readS := litC_of_head (L := L) agree (by decide) agree.knownMatch.nat_succ
    (ext.nat_succ.trans succ) ds ss world.peano.succ
  obtain ⟨B, eq, heads, list, packing⟩ := Layered.Check.byteTerms_of_schema (L := withTerms L v.en.t) (P := P)
    agree sch readN readS world.peano.litEq
  have present {slot : Option U32} {n : U32} (h : slot = some n) : slot.isSome :=
    Option.isSome_iff_exists.mpr ⟨n, h⟩
  exact ⟨B, eq, heads, ByteSlots.of_heads (L := L) agree ext
    ⟨present hu, present hl, present hi, present hc, present hm, present ho, present hk⟩
    heads list, packing⟩

/-- Closed checks obtained from a byte verifier run. The same list of literal heads
interprets the argument in the size and indexing cases. -/
def ByteVerified (L : LogicalWorld) (P : Peano L.E) (size : Bool) (f : Expr L.ζ 0 0) : Prop :=
  ∃ B : Layered.Check.ByteTerms L.E, B.P = P ∧ Layered.Check.ByteHeads L.B B ∧
    if size then Layered.Check.ByteHeads.SizeChecks B f
    else ∃ m, Layered.Check.ByteHeads.GetChecks B f m ∧ NatEq B.P m Nat.mod

/-- Combine the installed row readings and the selected schema run. Only indexing
uses a dependency, and its equation is for the exact Nat.mod returned by the closure. -/
theorem verifier_byte_equations {n : U32} {f : Expr L.ζ 0 0} {size : Bool}
    {closure : native.Closure} (st : VState G Δ v) (world : VWorld v S_drop g K₀ L P Bl)
    (nat : v.en.known.nat = some v.nat) (succ : v.en.known.nat_succ = some v.succ)
    (schema : (maskedNatFree v S_drop).ByteArrayTypeSchema)
    (foot : CFootprint (maskedNatFree v S_drop) g K₀ n) (kept : S_drop n = false)
    (head : DenotesHead L n 0 f) (next : v.next.val + 3 < 2 ^ 32)
    (dep : size = false → ∃ m h, native.Closure.get closure (toStr "Nat.mod") = .ok (some m) ∧
      CFootprint (maskedNatFree v S_drop) g K₀ m ∧ S_drop m = false ∧
      DenotesHead L m 0 h ∧ VerifiedClosed P Bl .mod h)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.byte_schemas v v.en.known n closure size
           body.eval body.entry q = .ok ((some (), w), rest)) :
    ByteVerified L P size f := by
  obtain ⟨B, rfl, heads, slots, _⟩ := world.byteSlots nat succ schema
  refine ⟨B, rfl, heads, ?_⟩
  cases size with
  | true =>
    exact verifier_byte_schemas_soundP (size := true) (modOp := f)
      st world slots foot kept head next (by simp) legal run
  | false =>
    obtain ⟨m, h, read, mf, mk, mh, proof⟩ := dep rfl
    refine ⟨h, ?_, verified_eq (verified_of_closed L.hE proof)⟩
    apply verifier_byte_schemas_soundP (size := false) (modOp := h)
      st world slots foot kept head next _ legal run
    intro _ j atJ
    obtain rfl := Option.some.inj (Result.ok_injective (read.symm.trans atJ))
    exact ⟨mf, mk, mh⟩

end Layered.Stateful.Native
