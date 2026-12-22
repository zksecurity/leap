import Layered.Stateful.Native.StringSlots

/-! The projection checked at the verifier's origin is instantiated in the
consumer's binding table, at the field chosen by its installed decoration. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check
open Model.Native

namespace Layered.Stateful.Native

variable {L : LogicalWorld} {P : Peano L.E} {D : CharTerms L.E P}

/-- All checks refer to the same byte package, character expansion and
projection term. Only the byte readings depend on the binding table. -/
def StringVerified (L : LogicalWorld) {P : Peano L.E} (D : CharTerms L.E P)
    (lhs : Expr L.ζ 0 1) : Prop :=
  ∃ (B : ByteTerms L.E), ByteHeads L.B B ∧
  ∃ (bytes : Expr L.ζ 0 0) (packing : B.Packing bytes) (S : Utf8Sem L.E),
    S.B = packing.utf8 ∧ S.charTy = D.char ∧ S.charOfNat = D.ofNat ∧
    S.nilChar = .app D.nil D.char ∧ S.consChar = .app D.cons D.char ∧
    S.Utf8SchC ∧ BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)) ∧
    NatEq S.B.P S.addOp Nat.add ∧ NatEq S.B.P S.divOp Nat.div ∧ NatEq S.B.P S.modOp Nat.mod ∧
    ClosedCheck L.E (tele1 S.listChar) (w bytes) lhs
      (ByteHeads.pack B (.app (w S.flatMapCharU8) (v 0)))

theorem StringVerified.of_restriction {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {t : term.Terms} {lhs : Expr L.ζ 0 1}
    (proof : StringVerified { L with B := restrictTable L.B safeAt kept, srcLevels := arenaCell t.u.levels } D lhs) : StringVerified L D lhs := by
  obtain ⟨B, heads, checks⟩ := proof
  exact ⟨B, byteHeads_of_restriction (L := L) heads, checks⟩

theorem StringVerified.project {ι : IndSig} {η : Head L.ζ (.inductive ι)} {so : Fin ι.nsorts}
    {c : Fin (ι.nctors so)} {hi : IsEmpty (Fin (ι.nindices so))}
    {ls : Fin ι.nlevels → Level 0} {u : Level 0}
    {field : Fin (ι.ctors so c).nfields ⊕ Fin (ι.ctors so c).nrecFields}
    (params : ι.nparams = 0) (heads : CharHeads L.B D)
    (proof : StringVerified L D
      (canonicalProjTerm L.E η (Head.here.map L.pre.sigs) so c hi ls u
        (fun i => Fin.elim0 (i.cast params)) field (.app (w D.ofList) (v 0))))
    (s : String) :
    ∃ (s0 b0 T : Expr L.ζ 0 0), litS L.E L.B s = some s0 ∧
      litB L.E L.B s.toUTF8.data.toList = some b0 ∧
      (L.E[.nil] ⊢ canonicalProjTerm L.E η (Head.here.map L.pre.sigs) so c hi ls u
        (fun i => Fin.elim0 (i.cast params)) field s0 ≡ b0 : T) := by
  obtain ⟨B, bh, bytes, packing, S, same, ch, ofn, ni, co, checks, ble, add, div, modEq, proj⟩ := proof
  have str := readUtf8String bh packing same (ch.symm ▸ heads.char) (ofn.symm ▸ heads.ofNat)
    ⟨D.nil, heads.nil, by rw [ni, ch]⟩ ⟨D.cons, heads.cons, by rw [co, ch]⟩ heads.ofList s
  obtain ⟨b, read, eq⟩ := utf8Projection (η := η) (so := so) (c := c) (hi := hi)
    (ls := ls) (u := u) (field := field) (ol := D.ofList) params L.hE bh packing same
    checks ble add div modEq proj s
  exact ⟨_, b, bytes, str, read, eq⟩

end Layered.Stateful.Native
