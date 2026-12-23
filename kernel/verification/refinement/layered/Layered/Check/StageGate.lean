import Layered.Check.StageKnown
import Layered.Check.LitReplays

/-!
# The literal gate between two stages

A later stage's known constants differ from an earlier stage's only where a slot was empty and the later stage
fills it with an added row whose display text is the slot's. When no added row carries a reserved constructor
name, the tables agree outside the literal kinds whose slots changed. A change to `Nat` affects all three
literal kinds. A change to a byte-array slot affects byte arrays and strings.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement (arenaCell)
open Layered.Nbe

namespace Layered.Check

private def byteGate (k1 k3 : nbe.Known) : Bool :=
  decide (k3.nat ≠ k1.nat ∨ k3.byte_array ≠ k1.byte_array ∨ k3.byte_array_mk ≠ k1.byte_array_mk ∨
    k3.array ≠ k1.array ∨ k3.array_mk ≠ k1.array_mk ∨ k3.uint8 ≠ k1.uint8 ∨
    k3.uint8_of_nat ≠ k1.uint8_of_nat ∨ k3.list ≠ k1.list ∨ k3.list_nil ≠ k1.list_nil ∨
    k3.list_cons ≠ k1.list_cons)

/-- Gate exactly those kinds for which a required slot changes. -/
def stageGate (k1 k3 : nbe.Known) : LitGate :=
  ⟨decide (k3.nat ≠ k1.nat),
   decide (byteGate k1 k3 = true ∨ k3.string ≠ k1.string ∨ k3.string_of_list ≠ k1.string_of_list ∨
     k3.char_ ≠ k1.char_ ∨ k3.char_of_nat ≠ k1.char_of_nat), byteGate k1 k3⟩

/-- A changed slot supplies its spelling, both table entries and its earlier schema position. -/
def ChangedSlot (k1 k3 : nbe.Known) (spells : List Lean.Name) (slots : List (Option U32)) : Prop :=
  ∃ (i : Nat) (nm : Lean.Name) (o1 o3 : Option U32), nm ∈ spells ∧ o1 ∈ slots ∧
    knownTexts[i]? = some (nm.toStringWithSep "." false) ∧
    (knownOptions k1)[i]? = some o1 ∧ (knownOptions k3)[i]? = some o3 ∧ o3 ≠ o1

theorem stageGate_nat {k1 k3 : nbe.Known} (h : (stageGate k1 k3).nat = true) :
    ChangedSlot k1 k3 natLitNames ([k1.nat]) := by
  exact ⟨0, `Nat, k1.nat, k3.nat, by decide, List.mem_cons_self, rfl, rfl, rfl,
    of_decide_eq_true h⟩

theorem stageGate_bytes {k1 k3 : nbe.Known} (h : (stageGate k1 k3).byteArray = true) :
    ChangedSlot k1 k3 byteArrayLitNames (World.byteArraySchemaNames k1) := by
  simp only [stageGate, byteGate, decide_eq_true_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, `Nat, k1.nat, k3.nat, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨16, `ByteArray, k1.byte_array, k3.byte_array, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨17, `ByteArray.mk, k1.byte_array_mk, k3.byte_array_mk, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨14, `Array, k1.array, k3.array, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨15, `Array.mk, k1.array_mk, k3.array_mk, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨18, `UInt8, k1.uint8, k3.uint8, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨19, `UInt8.ofNat, k1.uint8_of_nat, k3.uint8_of_nat, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨7, `List, k1.list, k3.list, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨8, `List.nil, k1.list_nil, k3.list_nil, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨9, `List.cons, k1.list_cons, k3.list_cons, by decide,
      by simp [World.byteArraySchemaNames], rfl, rfl, rfl, h⟩

theorem stageGate_str {k1 k3 : nbe.Known} (h : (stageGate k1 k3).str = true) :
    ChangedSlot k1 k3 strLitNames (World.stringSchemaNames k1) := by
  simp only [stageGate, decide_eq_true_eq] at h
  rcases h with h | h | h | h | h
  · obtain ⟨i, nm, o1, o3, hnm, hs, rest⟩ := stageGate_bytes (k1 := k1) (k3 := k3) h
    have subset : ∀ n ∈ byteArrayLitNames, n ∈ strLitNames := by decide
    exact ⟨i, nm, o1, o3, subset nm hnm, List.mem_append_right _ hs, rest⟩
  · exact ⟨3, `String, k1.string, k3.string, by decide,
      by simp [World.stringSchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨4, `String.ofList, k1.string_of_list, k3.string_of_list, by decide,
      by simp [World.stringSchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨5, `Char, k1.char_, k3.char_, by decide,
      by simp [World.stringSchemaNames], rfl, rfl, rfl, h⟩
  · exact ⟨6, `Char.ofNat, k1.char_of_nat, k3.char_of_nat, by decide,
      by simp [World.stringSchemaNames], rfl, rfl, rfl, h⟩

/-- The reserved constructor names, which no added row of a stage carries. -/
def reservedCtorTexts : List Str :=
  [toStr "Nat.zero", toStr "Nat.succ", toStr "Bool.true", toStr "Bool.false"]

/-- Two stages' known tables agree in both directions outside the gate of the slots that changed. -/
theorem stageGate_agrees {k1 k3 : nbe.Known} {added : List U32} {names : Nat → Option Str}
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ names n.val = some text))
    (hres : ∀ n ∈ added, ∀ text, names n.val = some text → text ∉ reservedCtorTexts)
    (hnatCtors : k3.nat ≠ k1.nat → k3.nat_zero = none ∧ k3.nat_succ = none) :
    KnownAgrees k3 k1 (stageGate k1 k3) ∧ KnownAgrees k1 k3 (stageGate k1 k3) := by
  have hfixed : ∀ (i : Nat) (text : Str), (knownTexts.map toStr)[i]? = some text → text ∈ reservedCtorTexts →
      ∀ o1 o3, (knownOptions k1)[i]? = some o1 → (knownOptions k3)[i]? = some o3 → o3 = o1 := by
    intro i text ht hr o1 o3 h1 h3
    rcases hcls i text o1 o3 ht h1 h3 with h | ⟨-, n, hn, -, hnt⟩
    · exact h
    · exact absurd hr (hres n hn text hnt)
  have hz : k3.nat_zero = k1.nat_zero :=
    hfixed 1 (toStr "Nat.zero") (by simp [knownTexts]) (by simp [reservedCtorTexts]) _ _ (by simp [knownOptions])
      (by simp [knownOptions])
  have hs : k3.nat_succ = k1.nat_succ :=
    hfixed 2 (toStr "Nat.succ") (by simp [knownTexts]) (by simp [reservedCtorTexts]) _ _ (by simp [knownOptions])
      (by simp [knownOptions])
  have ht : k3.bool_true = k1.bool_true :=
    hfixed 10 (toStr "Bool.true") (by simp [knownTexts]) (by simp [reservedCtorTexts]) _ _ (by simp [knownOptions])
      (by simp [knownOptions])
  have hf : k3.bool_false = k1.bool_false :=
    hfixed 11 (toStr "Bool.false") (by simp [knownTexts]) (by simp [reservedCtorTexts]) _ _ (by simp [knownOptions])
      (by simp [knownOptions])
  have gn : (stageGate k1 k3).nat = true → (stageGate k1 k3).byteArray = true := by
    simp only [stageGate, byteGate, decide_eq_true_eq]
    exact Or.inl
  have gb : (stageGate k1 k3).byteArray = true → (stageGate k1 k3).str = true := by
    simp only [stageGate, decide_eq_true_eq]
    exact Or.inl
  refine ⟨⟨gn, gb, fun h => ?_, fun h => ?_, fun h => ?_, hz.symm, hs.symm, ht.symm, hf.symm, fun h => ?_⟩,
    ⟨gn, gb, fun h => ?_, fun h => ?_, fun h => ?_, hz, hs, ht, hf, fun h => ?_⟩⟩
  all_goals simp only [stageGate, byteGate, decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_not] at h
  · exact h.symm
  · obtain ⟨-, a, b, c, d, e, f, g, i, j⟩ := h
    exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm, g.symm, i.symm, j.symm⟩
  · obtain ⟨-, a, b, c, d⟩ := h
    exact ⟨a.symm, b.symm, c.symm, d.symm⟩
  · exact hnatCtors h
  · exact h
  · exact h.2
  · exact h.2
  · obtain ⟨h1, h2⟩ := hnatCtors h
    exact ⟨hz ▸ h1, hs ▸ h2⟩

/-- A slot the gate opens was empty at the earlier stage. -/
theorem stageGate_empty {k1 k3 : nbe.Known} {added : List U32} {names : Nat → Option Str}
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ names n.val = some text)) :
    ((stageGate k1 k3).nat = true → k1.nat = none) ∧
    ((stageGate k1 k3).str = true → none ∈ World.stringSchemaNames k1) ∧
    ((stageGate k1 k3).byteArray = true → none ∈ World.byteArraySchemaNames k1) := by
  have empty {spells slots} (h : ChangedSlot k1 k3 spells slots) : none ∈ slots := by
    obtain ⟨i, nm, o1, o3, _, mem, text, h1, h3, ne⟩ := h
    rcases hcls i (toStr (nm.toStringWithSep "." false)) o1 o3 (by simp [text]) h1 h3 with eq | ⟨rfl, _⟩
    · exact (ne eq).elim
    · exact mem
  exact ⟨fun h => (List.mem_singleton.mp (empty (stageGate_nat h))).symm,
    fun h => empty (stageGate_str h), fun h => empty (stageGate_bytes h)⟩

end Layered.Check
