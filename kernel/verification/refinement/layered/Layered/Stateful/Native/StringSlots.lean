import Layered.Check.StringRows
import Layered.Stateful.Native.ByteReceipt

/-! Binding table and known-slot transport for the character declarations
selected by a successful string verifier. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check
open Model.Native

namespace Layered.Stateful.Native

variable {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {k kw : nbe.Known}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}

/-- A successful literal read is preserved whenever the restricted table
supports the same spelling. Its coordinate and the decoration stay fixed. -/
private theorem litC_to_restriction {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {sp : Lean.Name} {us : List (Level 0)} {f : Expr L.ζ 0 0}
    (support : ∃ occ, (restrictTable L.B safeAt kept).support sp = some occ)
    (read : litC L.E L.B sp us = some f) :
    litC L.E (restrictTable L.B safeAt kept) sp us = some f := by
  by_cases hk : kept sp
  · simpa [litC, restrictTable, hk, denoteCoord] using read
  · simp [restrictTable, hk] at support

/-- Character names in the consumer's literal expansion were already
supported at the successful verifier run. The use of a slot needs its
positive resolution in the captured key, not equality of the two keys. -/
theorem charHeads_to_restriction {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {D : CharTerms L.E P}
    (w : LiteralWorld t ev ctx k kw S g K
      { L with B := restrictTable L.B safeAt kept, srcLevels := arenaCell t.u.levels } P Bl)
    (clean : StringKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (rows : SafeLiteralRows ev k (toStr "String.ofList")) (reads : CharHeads L.B D) :
    CharHeads (restrictTable L.B safeAt kept) D := by
  obtain ⟨_, envOK⟩ := w.phys.envOK
  obtain ⟨st, ol, ch, ofn, _, _, _, _, _, li, ni, co⟩ := clean
  have slotSupport {sp : Lean.Name} {a b : Option U32}
      (fixed : sp ∈ fixedSpellings) (known : b = g.resolve sp)
      (extend : ∀ i, a = some i → b = some i) (visible : ∀ i, b = some i → S i = false)
      (used : a ∈ literalSlots k (toStr "String.ofList")) :
      ∃ occ, (restrictTable L.B safeAt kept).support sp = some occ := by
    obtain ⟨n, d, slot, found, flags⟩ := rows a used
    have key := extend n slot
    have row := (w.sub.decl_clean n (visible n key)).trans (natFreeWorld_decl_of_lookup envOK found)
    obtain ⟨occ, _, support⟩ := Layered.Nbe.Sound.resolve_known_safe w.agree fixed known key row flags
    exact ⟨occ, support⟩
  have names := w.agree.knownMatch
  exact {
    str := litC_to_restriction (L := L)
      (slotSupport (by decide) names.string w.ext.string st (by simp [literalSlots])) reads.str
    ofList := litC_to_restriction (L := L)
      (slotSupport (by decide) names.string_of_list w.ext.string_of_list ol (by simp [literalSlots])) reads.ofList
    char := litC_to_restriction (L := L)
      (slotSupport (by decide) names.char_ w.ext.char_ ch (by simp [literalSlots])) reads.char
    ofNat := litC_to_restriction (L := L)
      (slotSupport (by decide) names.char_of_nat w.ext.char_of_nat ofn (by simp [literalSlots])) reads.ofNat
    list := litC_to_restriction (L := L)
      (slotSupport (by decide) names.list w.ext.list li (by simp [literalSlots])) reads.list
    nil := litC_to_restriction (L := L)
      (slotSupport (by decide) names.list_nil w.ext.list_nil ni (by simp [literalSlots])) reads.nil
    cons := litC_to_restriction (L := L)
      (slotSupport (by decide) names.list_cons w.ext.list_cons co (by simp [literalSlots])) reads.cons }

/-- The constant applications in the string verifier use the captured key.
The list operations are instantiated at level zero. -/
structure CharSlots (v : native.Verifier) (S : U32 → Bool) (g : GenContextC)
    (K : U32 → Prop) (L : LogicalWorld) {P : Peano L.E} (D : CharTerms L.E P) (k : nbe.Known) :
    Prop where
  str : LiteralSlot v S g K L k.string List.nil D.str
  ofList : LiteralSlot v S g K L k.string_of_list List.nil D.ofList
  char : LiteralSlot v S g K L k.char_ List.nil D.char
  ofNat : LiteralSlot v S g K L k.char_of_nat List.nil D.ofNat
  list : LiteralSlot v S g K L k.list ([.zero]) D.list
  nil : LiteralSlot v S g K L k.list_nil ([.zero]) D.nil
  cons : LiteralSlot v S g K L k.list_cons ([.zero]) D.cons

theorem VWorld.charSlots {v : native.Verifier} {D : CharTerms L.E P}
    (w : VWorld v S g K L P Bl)
    (rows : SafeLiteralRows ev v.en.known (toStr "String.ofList"))
    (reads : CharHeads L.B D) : CharSlots v S g K L D v.en.known := by
  obtain ⟨kn, ext, _, _, agree⟩ := w.world
  have same {a b : Option U32} (extend : ∀ i, a = some i → b = some i)
      (used : a ∈ literalSlots v.en.known (toStr "String.ofList")) : a = b := by
    obtain ⟨n, _, found, _⟩ := rows a used
    exact found.trans (extend _ found).symm
  have names := agree.knownMatch
  exact {
    str := .of_litC agree (by decide)
      ((same ext.string (by simp [literalSlots])).trans names.string) reads.str
    ofList := .of_litC agree (by decide)
      ((same ext.string_of_list (by simp [literalSlots])).trans names.string_of_list) reads.ofList
    char := .of_litC agree (by decide)
      ((same ext.char_ (by simp [literalSlots])).trans names.char_) reads.char
    ofNat := .of_litC agree (by decide)
      ((same ext.char_of_nat (by simp [literalSlots])).trans names.char_of_nat) reads.ofNat
    list := .of_litC agree (by decide)
      ((same ext.list (by simp [literalSlots])).trans names.list) reads.list
    nil := .of_litC agree (by decide)
      ((same ext.list_nil (by simp [literalSlots])).trans names.list_nil) reads.nil
    cons := .of_litC agree (by decide)
      ((same ext.list_cons (by simp [literalSlots])).trans names.list_cons) reads.cons }

end Layered.Stateful.Native
