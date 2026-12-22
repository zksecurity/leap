import Layered.Stateful.Native.LiteralRows

/-! Visibility of the literal package in the masked predecessor of a block. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms Layered.Check Layered.Nbe

namespace Layered.Stateful.Native

/-- Block heads are fresh for the entry table. Every safe row of the entry
environment is unchanged in the stage environment. -/
structure EntryMask (entry current : env.Environment) (hide : U32 → Bool) : Prop where
  keys : IndexExtends entry.name_keys current.name_keys
  rows : RowsKept entry current
  fresh : ∀ n d, lookupDeclInMap entry.decls n = .ok (some d) → declSafe d → hide n = false

theorem EntryMask.refl (ev : env.Environment) : EntryMask ev ev (fun _ => false) :=
  ⟨.refl _, fun _ d hd => ⟨d, hd, RowKept.refl d⟩, fun _ _ _ _ => rfl⟩

variable {entry ev : env.Environment} {hide : U32 → Bool}
  {t : term.Terms} {ctx : synthetic.Context} {k : nbe.Known} {rows : U32 → Option env.Decl}
  {g : GenContextC} {n : U32} {s : String}

private theorem EntryMask.visible (h : EntryMask entry ev hide) (table : EnvRows ev rows)
    {m d} (atEntry : lookupDeclInMap entry.decls m = .ok (some d)) (safe : declSafe d) :
    (maskWorld (staticWorld t ev ctx k) hide).decl m = some (declInfo d) := by
  have found := Result.ok_injective ((table.map m).symm.trans (h.rows.safe atEntry safe))
  have read : ev.get_opt m = .ok (some d) := by rw [env_get_opt_rows table, found]
  simp only [maskWorld, h.fresh m d atEntry safe, Bool.false_eq_true, ↓reduceIte, staticWorld]
  split
  · rename_i hex
    rw [Option.some.inj (Result.ok_injective (hex.choose_spec.symm.trans read))]
  · rename_i absent
    exact (absent ⟨d, read⟩).elim

/-- A fixed slot read by the verifier is safe and visible at the same handle. -/
private theorem visible_slot (h : EntryMask entry ev hide) (table : EnvRows ev rows)
    (auth : EntryAuthorized entry k n) (spelling : native.spelling ev n = .ok s)
    (literal : native.Op.of (toStr s) = .ok none) {sp : Lean.Name}
    (i : Nat) (text : Str) (atText : (knownTexts.map toStr)[i]? = some text)
    (slot : nbe.Known → Option U32) (atSlot : ∀ a, (knownOptions a)[i]? = some (slot a))
    (used : ∀ a, slot a ∈ literalSlots a (toStr s)) (matchSlot : slot k = g.resolve sp) :
    ∃ m d, g.resolve sp = some m ∧ (maskWorld (staticWorld t ev ctx k) hide).decl m = some d ∧ d.Safe := by
  obtain ⟨m, d, eq, found, flags⟩ :=
    entry_literal_slot auth h.keys spelling literal i text atText slot atSlot used
  exact ⟨m, declInfo d, matchSlot.symm.trans eq, h.visible table found flags, flags⟩

/-- The byte rows are present for all three literal selectors. -/
theorem EntryMask.bytes (h : EntryMask entry ev hide) (table : EnvRows ev rows)
    (auth : EntryAuthorized entry k n) (spelling : native.spelling ev n = .ok s)
    (literal : native.Op.of (toStr s) = .ok none)
    (known : GenKnownMatch (maskWorld (staticWorld t ev ctx k) hide) g) :
    ∀ sp ∈ byteArrayLitNames, ∃ m d, g.resolve sp = some m ∧
      (maskWorld (staticWorld t ev ctx k) hide).decl m = some d ∧ d.Safe := by
  intro sp mem
  simp only [byteArrayLitNames, Leap.SessionTheory.byteArrayLiteralNames, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact visible_slot h table auth spelling literal 16 (toStr "ByteArray") rfl (·.byte_array) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.byte_array
  · exact visible_slot h table auth spelling literal 17 (toStr "ByteArray.mk") rfl (·.byte_array_mk) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.byte_array_mk
  · exact visible_slot h table auth spelling literal 14 (toStr "Array") rfl (·.array) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.array
  · exact visible_slot h table auth spelling literal 15 (toStr "Array.mk") rfl (·.array_mk) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.array_mk
  · exact visible_slot h table auth spelling literal 18 (toStr "UInt8") rfl (·.uint8) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.uint8
  · exact visible_slot h table auth spelling literal 19 (toStr "UInt8.ofNat") rfl (·.uint8_of_nat) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.uint8_of_nat
  · exact visible_slot h table auth spelling literal 7 (toStr "List") rfl (·.list) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.list
  · exact visible_slot h table auth spelling literal 8 (toStr "List.nil") rfl (·.list_nil) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.list_nil
  · exact visible_slot h table auth spelling literal 9 (toStr "List.cons") rfl (·.list_cons) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.list_cons
  · exact visible_slot h table auth spelling literal 0 (toStr "Nat") rfl (·.nat) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.nat
  · exact visible_slot h table auth spelling literal 1 (toStr "Nat.zero") rfl (·.nat_zero) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.nat_zero
  · exact visible_slot h table auth spelling literal 2 (toStr "Nat.succ") rfl (·.nat_succ) (fun _ => rfl)
      (by intro a; unfold literalSlots; split <;> simp) known.nat_succ

private theorem not_nat_of_initial {s : String} (fits : s.toByteArray.size ≤ U32.max)
    (ascii : ∀ c ∈ s.toList, c.toNat < 128) (first : (s.toList.map Char.toNat).head? ≠ some 78) :
    native.Op.of (toStr s) = .ok none := by
  have misses : core.slice.Slice.starts_with core.cmp.PartialEqU8 (toStr s)
      (Array.to_slice (Array.make 4#usize ([78#u8, 97#u8, 116#u8, 46#u8]))) = .ok false := by
    rw [← toStr_ascii fits ascii] at first
    simp only [core.slice.Slice.starts_with, to_slice_make_val, List.length_cons, List.length_nil]
    cases heq : (toStr s).val with
    | nil => simp
    | cons x xs =>
      rw [heq] at first
      have ne : x ≠ 78#u8 := by rintro rfl; exact first rfl
      split
      · simp [pure, ne]
      · rfl
  unfold native.Op.of
  rw [core.str.Str.as_bytes]
  erw [bind_ok]
  simp only [lift, bind_ok, misses, Bool.false_eq_true, ↓reduceIte]

theorem stringOfList_not_nat : native.Op.of (toStr "String.ofList") = .ok none :=
  not_nat_of_initial (lit_fits _ (by decide)) (by simp) (by decide)

theorem byteSize_not_nat : native.Op.of (toStr "ByteArray.size") = .ok none :=
  not_nat_of_initial (lit_fits _ (by decide)) (by simp) (by decide)

theorem byteGet_not_nat : native.Op.of (toStr "ByteArray.getAsNat!") = .ok none :=
  not_nat_of_initial (lit_fits _ (by decide)) (by simp) (by decide)

/-- String projection also uses the character conversions and string heads. -/
theorem EntryMask.string (h : EntryMask entry ev hide) (table : EnvRows ev rows)
    (auth : EntryAuthorized entry k n) (spelling : native.spelling ev n = .ok "String.ofList")
    (known : GenKnownMatch (maskWorld (staticWorld t ev ctx k) hide) g) :
    ∀ sp ∈ strLitNames, ∃ m d, g.resolve sp = some m ∧
      (maskWorld (staticWorld t ev ctx k) hide).decl m = some d ∧ d.Safe := by
  have literal : native.Op.of (toStr "String.ofList") = .ok none := stringOfList_not_nat
  intro sp mem
  have cases' : sp = `String ∨ sp = `String.ofList ∨ sp = `Char ∨ sp = `Char.ofNat ∨ sp ∈ byteArrayLitNames :=
    (by decide : ∀ x ∈ strLitNames, x = `String ∨ x = `String.ofList ∨ x = `Char ∨
      x = `Char.ofNat ∨ x ∈ byteArrayLitNames) sp mem
  rcases cases' with rfl | rfl | rfl | rfl | rest
  · exact visible_slot h table auth spelling literal 3 (toStr "String") rfl (·.string) (fun _ => rfl)
      (by intro a; simp [literalSlots]) known.string
  · exact visible_slot h table auth spelling literal 4 (toStr "String.ofList") rfl (·.string_of_list) (fun _ => rfl)
      (by intro a; simp [literalSlots]) known.string_of_list
  · exact visible_slot h table auth spelling literal 5 (toStr "Char") rfl (·.char_) (fun _ => rfl)
      (by intro a; simp [literalSlots]) known.char_
  · exact visible_slot h table auth spelling literal 6 (toStr "Char.ofNat") rfl (·.char_of_nat) (fun _ => rfl)
      (by intro a; simp [literalSlots]) known.char_of_nat
  · exact h.bytes table auth spelling literal known sp rest

end Layered.Stateful.Native
