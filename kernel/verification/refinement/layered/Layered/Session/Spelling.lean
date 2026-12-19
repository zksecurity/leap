import Layered.Check.FreshUniverse
import Layered.Session.Core

/-!
# Display texts of fixed spellings

A fixed spelling has only nonempty ASCII components without a dot or a number sign. Its display text is its components joined by dots, and no other key has that text: an escaped component contributes a guillemet byte, a numeral a number sign after its dot, and splitting a plain display at its last dot recovers the component and the parent's display. Structural decoding is injective on occupied slots, so the slot whose text is a fixed spelling's display is the slot that denotes it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Check Layered.Nbe

namespace Layered.Session

/-! ### Bytes of texts -/

/-- The bytes of a text. -/
def bv (s : Str) : List Nat := s.val.map (·.val)

/-- The UTF-8 bytes of a Lean string. -/
def sbv (s : String) : List Nat := s.toByteArray.toList.map UInt8.toNat

theorem bv_strOfString {s : String} {x : Str} (h : StdModel.strOfString s = Result.ok x) : bv x = sbv s := by
  unfold StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp only [bv, sbv, Slice.from_val, List.map_map]
    exact List.map_congr_left (fun _ _ => rfl)
  · simp at h

theorem bv_stringOfStr {x : Str} {t : String} (h : StdModel.stringOfStr x = Result.ok t) : bv x = sbv t :=
  bv_strOfString (strOfString_stringOfStr h)

theorem sbv_append (s t : String) : sbv (s ++ t) = sbv s ++ sbv t := by
  simp only [sbv, String.toByteArray_append, byteArray_toList, ByteArray.data_append, Array.toList_append,
    List.map_append]

theorem sbv_push (s : String) (c : Char) : sbv (s.push c) = sbv s ++ sbv (String.singleton c) := by
  simp only [sbv, String.toByteArray_push, String.toByteArray_singleton, byteArray_toList, ByteArray.data_append,
    Array.toList_append, List.map_append]

theorem sbv_empty : sbv "" = [] := by
  simp [sbv, byteArray_toList]

theorem sbv_ascii {s : String} (ha : ∀ c ∈ s.toList, c.toNat < 128) : sbv s = s.toList.map Char.toNat := by
  unfold sbv
  rw [byteArray_toList, ← String.utf8Encode_toList]
  simp only [List.utf8Encode, List.toList_data_toByteArray]
  exact utf8_ascii_map _ ha

theorem sbv_eq_encode (s : String) : sbv s = (s.toList.flatMap String.utf8EncodeChar).map UInt8.toNat := by
  unfold sbv
  rw [byteArray_toList, ← String.utf8Encode_toList]
  simp only [List.utf8Encode, List.toList_data_toByteArray]

theorem sbv_singleton_ascii {c : Char} (h : c.toNat < 128) : sbv (String.singleton c) = [c.toNat] := by
  rw [sbv_ascii (by simpa using h)]
  simp

/-- `strToUTF8?` reads exactly the text whose bytes it decodes. -/
theorem strToUTF8_bytes {s : Str} {str : String} (h : strToUTF8? s = some str) : bv s = sbv str := by
  unfold strToUTF8? String.fromUTF8? at h
  split at h
  · cases h
    unfold sbv bv
    rw [String.fromUTF8_eq_ofByteArray, byteArray_toList]
    change _ = (Array.map (fun b : U8 => b.val.toUInt8) s.val.toArray).toList.map UInt8.toNat
    rw [Array.toList_map, List.toList_toArray, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    change b.val = b.val.toUInt8.toNat
    have := b.hBounds
    simp only [Nat.toUInt8, UScalarTy.U8_numBits_eq] at *
    exact (UInt8.toNat_ofNat_of_lt' (by have : UInt8.size = 256 := rfl; omega)).symm
  · cases h

/-- Two texts that decode to the same string are equal. -/
theorem strToUTF8_inj {s t : Str} {str : String} (hs : strToUTF8? s = some str) (ht : strToUTF8? t = some str) :
    s = t := by
  have h := (strToUTF8_bytes hs).trans (strToUTF8_bytes ht).symm
  apply Slice.ext
  exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab) h

/-- A text whose bytes are a string's bytes decodes to that string. -/
theorem strToUTF8_of_bytes {s : Str} {str : String} (h : bv s = sbv str) : strToUTF8? s = some str := by
  unfold strToUTF8?
  have hb : ByteArray.mk (s.val.toArray.map fun b => b.val.toUInt8) = str.toByteArray := by
    apply ByteArray.ext
    apply Array.ext'
    simp only [Array.toList_map]
    have h' := congrArg (List.map (fun n : Nat => n.toUInt8)) h
    simp only [bv, sbv, List.map_map, byteArray_toList] at h'
    refine (List.map_congr_left fun b _ => ?_).trans (h'.trans ?_)
    · simp
    · conv_rhs => rw [← List.map_id str.toByteArray.data.toList]
      exact List.map_congr_left fun b _ => by simp
  rw [hb, String.fromUTF8?]
  simp [str.isValidUTF8]

theorem rec_ascii : ∀ c ∈ "rec".toList, c.toNat < 128 := by
  intro c hc
  have h : ("rec".toList.all fun c => decide (c.toNat < 128)) = true := by decide
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h c hc

theorem rec_utf8 : strToUTF8? (toStr "rec") = some "rec" := by
  apply strToUTF8_of_bytes
  unfold bv
  rw [toStr_ascii (s := "rec") (lit_fits _ (by decide)) rec_ascii, sbv_ascii rec_ascii]

/-! ### The escape scan -/

/-- A scan that finds nothing has seen no dot from its start on. -/
theorem needs_escape_loop_nodot :
    ∀ (b : Slice U8) (i : Usize) (f : U8) (out : _root_.Sum Unit Unit), env.needs_escape_loop b i f = Result.ok out →
      out = .inr () → ∀ j (hj : j < b.val.length), i.val ≤ j → (b.val[j]'hj).val ≠ 46 := by
  partial_induct env.needs_escape_loop
  intro loop ih b i f out h hout j hj hij
  dsimp only at h
  split at h
  · rename_i hi
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    have hxi := slice_index_usize_eq hx
    by_cases hx46 : x = 46#u8
    · simp only [hx46, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      cases hout
    · simp only [hx, hx46, ↓reduceIte, bind_ok] at h
      obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, hsv⟩ := bind_eq_ok hsv
      cases s1 with
      | inr _ =>
        cases Result.ok_injective hsv
        cases Result.ok_injective h
        cases hout
      | inl _ =>
        obtain ⟨i4, hi4, hsv⟩ := bind_eq_ok hsv
        cases Result.ok_injective hsv
        have hlen : i.val < b.val.length := by
          have := Slice.len_val b
          scalar_tac
        have hi4v : i4.val = i.val + 1 := by
          rw [← Result.ok_injective hi4]
          exact Leap.Refinement.Models.usize_wrapping_succ_val i hlen b.property
        rcases Nat.lt_or_ge i.val j with hlt | hle
        · exact ih _ _ _ _ h hout j hj (by omega)
        · have hji : j = i.val := by omega
          subst hji
          rw [List.getElem?_eq_getElem hj] at hxi
          cases Option.some.inj hxi
          exact fun he => hx46 (UScalar.eq_of_val_eq (by simpa using he))
  · cases Result.ok_injective h
    rename_i hi
    have := Slice.len_val b
    exfalso
    scalar_tac

/-- A component that needs no escape is nonempty, does not start with a number sign and has no dot. -/
theorem needs_escape_false {part : Str} (h : env.needs_escape part = Result.ok false) :
    part.val ≠ [] ∧ (∀ x, part.val.head? = some x → x.val ≠ 35) ∧ ∀ x ∈ part.val, x.val ≠ 46 := by
  unfold env.needs_escape at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  simp only [core.str.Str.as_bytes] at hb0
  cases Result.ok_injective hb0
  obtain ⟨be, hbe, h⟩ := bind_eq_ok h
  simp only [core.slice.Slice.is_empty] at hbe
  cases Result.ok_injective hbe
  split at h
  · cases Result.ok_injective h
  · rename_i hemp
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    have hx0 : part.val.head? = some x := by
      rw [List.head?_eq_getElem?]
      exact slice_index_usize_eq hx
    split at h
    · cases Result.ok_injective h
    · rename_i hx35
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ => cases Result.ok_injective h
      | inr _ =>
        refine ⟨fun he => by simp [he] at hx0, fun y hy => ?_, fun y hy => ?_⟩
        · rw [hx0] at hy
          cases Option.some.inj hy
          exact fun he => hx35 (UScalar.eq_of_val_eq (by simpa using he))
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          exact needs_escape_loop_nodot _ _ _ _ hs rfl j hj (Nat.zero_le _)

/-- The escape scan over bytes that are neither a dot nor a guillemet's lead byte finds nothing. -/
private theorem needs_escape_loop_plain :
    ∀ (b : Slice U8) (i : Usize) (f : U8) (out : _root_.Sum Unit Unit), env.needs_escape_loop b i f = Result.ok out →
      (∀ x ∈ b.val, x.val ≠ 46 ∧ x.val ≠ 194) → out = .inr () := by
  partial_induct env.needs_escape_loop
  intro loop ih b i f out h hb
  dsimp only at h
  split at h
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    have hxm : x ∈ b.val := List.mem_of_getElem? (slice_index_usize_eq hx)
    obtain ⟨h46, h194⟩ := hb x hxm
    have hx46 : x ≠ 46#u8 := fun he => h46 (by rw [he]; rfl)
    have hx194 : x ≠ 194#u8 := fun he => h194 (by rw [he]; rfl)
    simp only [hx, hx46, hx194, ↓reduceIte, bind_ok] at h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at hsv
    cases Result.ok_injective hsv
    exact ih _ _ _ _ h hb
  · cases Result.ok_injective h
    rfl

/-- A nonempty text of bytes other than a dot or a guillemet's lead byte, not starting with `#`, needs
no escaping. -/
private theorem needs_escape_plain {part : Str} {e : Bool} (h : env.needs_escape part = Result.ok e) (hne : part.val ≠ [])
    (hh : ∀ x, part.val.head? = some x → x.val ≠ 35) (hb : ∀ x ∈ part.val, x.val ≠ 46 ∧ x.val ≠ 194) :
    e = false := by
  unfold env.needs_escape at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  simp only [core.str.Str.as_bytes] at hb0
  cases Result.ok_injective hb0
  obtain ⟨be, hbe, h⟩ := bind_eq_ok h
  simp only [core.slice.Slice.is_empty] at hbe
  cases Result.ok_injective hbe
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp (by simpa using hemp)) hne
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    have hx0 : part.val.head? = some x := by
      rw [List.head?_eq_getElem?]
      exact slice_index_usize_eq hx
    have hx35 : x ≠ 35#u8 := fun he => hh x hx0 (by rw [he]; rfl)
    simp only [hx35, ↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    rw [needs_escape_loop_plain _ _ _ _ hs hb] at h
    cases Result.ok_injective h
    rfl

/-! ### Display texts -/

private theorem str_display_scan {names : verified_arena.Arena (alloc.sync.Arc Str)} {pre : U32}
    {part d : alloc.sync.Arc Str} {buf buf' : String}
    (h : env.format_str_display names pre part buf = Result.ok (d, buf')) :
    ∃ b, env.needs_escape part = Result.ok b := by
  unfold env.format_str_display at h
  simp only [lift, bind_ok, alloc.sync.Arc.deref, alloc.string.String.clear, alloc.string.String.push] at h
  by_cases root : pre = 0#u32
  · simp only [root, ↓reduceIte] at h
    peel h as ⟨b, hb⟩
    exact ⟨b, hb⟩
  · simp only [root, ↓reduceIte] at h
    peel h as ⟨p, hp⟩
    peel h as ⟨text, htext⟩
    peel h as ⟨b, hb⟩
    exact ⟨b, hb⟩

/-- At the root prefix a component that needs no escape is its own display text. -/
theorem str_display_root_plain {names : verified_arena.Arena (alloc.sync.Arc Str)} {part d : alloc.sync.Arc Str}
    {buf buf' : String} (hesc : env.needs_escape part = Result.ok false)
    (h : env.format_str_display names 0#u32 part buf = Result.ok (d, buf')) : d = part := by
  unfold env.format_str_display at h
  simp only [↓reduceIte, lift, alloc.sync.Arc.deref, hesc, bind_ok, Bool.false_eq_true,
    alloc.sync.Arc.clone] at h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

/-- Under a nonroot prefix the display text of a component that needs no escape is the prefix's text, a dot and
the component. -/
theorem str_display_bytes {names : verified_arena.Arena (alloc.sync.Arc Str)} {pre : U32}
    {part d : alloc.sync.Arc Str} {buf buf' : String} (hpre : pre ≠ 0#u32)
    (hesc : env.needs_escape part = Result.ok false)
    (h : env.format_str_display names pre part buf = Result.ok (d, buf')) :
    ∃ p, arenaCell names pre.val = some p ∧ bv d = bv p ++ 46 :: bv part := by
  unfold env.format_str_display at h
  simp only [hpre, ↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref, hesc,
    Bool.false_eq_true, alloc.string.String.clear, alloc.string.String.push,
    alloc.string.String.as_str, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at h
  peel h as ⟨p, hp⟩
  have hc := arenaCell_of_index (α := alloc.sync.Arc Str) hp
  rw [Layered.Terms.cast_usize_val] at hc
  refine ⟨p, hc, ?_⟩
  simp only [alloc.string.String.push_str, Aeneas.Std.bind_assoc, bind_ok] at h
  peel h as ⟨left, hleft⟩
  peel h as ⟨right, hright⟩
  peel h as ⟨out, hout⟩
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [bv_strOfString hout, sbv_append, sbv_push, sbv_append, sbv_empty,
    ← bv_stringOfStr hleft, ← bv_stringOfStr hright, sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
  simp

/-- The display text of a component that needs an escape has a guillemet lead byte. -/
theorem str_display_escaped {names : verified_arena.Arena (alloc.sync.Arc Str)} {pre : U32}
    {part d : alloc.sync.Arc Str} {buf buf' : String} (hesc : env.needs_escape part = Result.ok true)
    (h : env.format_str_display names pre part buf = Result.ok (d, buf')) : 194 ∈ bv d := by
  have tail {base mid : String} (push : alloc.string.String.push_str (base.push (Char.ofNat 171)) part = Result.ok mid)
      (bytes : StdModel.strOfString (mid.push (Char.ofNat 187)) = Result.ok d) : 194 ∈ bv d := by
    unfold alloc.string.String.push_str at push
    obtain ⟨suffix, _, push⟩ := bind_eq_ok push
    cases Result.ok_injective push
    rw [bv_strOfString bytes, sbv_push, sbv_append, sbv_push]
    have guillemet : sbv "«" = [194, 171] := by
      rw [sbv_eq_encode]
      decide
    simp [guillemet]
  unfold env.format_str_display at h
  simp only [lift, bind_ok, alloc.sync.Arc.deref, hesc, ↓reduceIte, alloc.string.String.clear, alloc.string.String.push,
    alloc.string.String.as_str, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at h
  by_cases root : pre = 0#u32
  · simp only [root, ↓reduceIte] at h
    peel h as ⟨mid, hmid⟩
    peel h as ⟨out, hout⟩
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    exact tail hmid hout
  · simp only [root, ↓reduceIte] at h
    peel h as ⟨p, hp⟩
    peel h as ⟨start, hstart⟩
    peel h as ⟨mid, hmid⟩
    peel h as ⟨out, hout⟩
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    exact tail hmid hout

theorem push_digit_prefix {text out : String} {d : Usize} (h : env.push_digit text d = Result.ok out) :
    ∃ D, out = text ++ D := by
  unfold env.push_digit at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  unfold alloc.string.String.push_str at h
  obtain ⟨R, _, h⟩ := bind_eq_ok h
  exact ⟨R, (Result.ok_injective h).symm⟩

theorem push_reversed_digits_loop_prefix :
    ∀ (iter : core.iter.adapters.rev.Rev (alloc.vec.into_iter.IntoIter U8)) (text out : String),
      env.push_reversed_digits_loop iter text = Result.ok out → ∃ D, out = text ++ D := by
  partial_induct env.push_reversed_digits_loop
  intro loop ih iter text out h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => exact ⟨"", by rw [← Result.ok_injective h]; simp⟩
  | some digit =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨D1, rfl⟩ := push_digit_prefix ht1
    obtain ⟨D2, rfl⟩ := ih _ _ _ h
    exact ⟨D1 ++ D2, by simp [String.append_assoc]⟩

private theorem push_decimal_prefix (text : String) :
    ∀ n out, env.push_decimal text n = Result.ok out → ∃ D, out = text ++ D := by
  partial_induct env.push_decimal
  intro loop ih n out h
  dsimp only at h
  split at h
  · peel h as ⟨q, hq⟩
    peel h as ⟨base, hBase⟩
    peel h as ⟨digit, hdigit⟩
    obtain ⟨D₁, rfl⟩ := ih _ _ hBase
    obtain ⟨D₂, rfl⟩ := push_digit_prefix h
    exact ⟨D₁ ++ D₂, by simp [String.append_assoc]⟩
  · peel h as ⟨digit, hdigit⟩
    exact push_digit_prefix h

/-- The big-number decimal writer appends to its text. -/
theorem push_big_decimal_prefix {text out : String} {n : num_bigint.biguint.BigUint}
    (h : env.push_big_decimal text n = Result.ok out) : ∃ D, out = text ++ D := by
  unfold env.push_big_decimal at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨D1, rfl⟩ := push_digit_prefix ht1
    unfold env.push_reversed_digits at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨D2, rfl⟩ := push_reversed_digits_loop_prefix _ _ _ h
    exact ⟨D1 ++ D2, by simp [String.append_assoc]⟩
  | some _ => exact push_decimal_prefix _ _ _ h

/-- A numeral's display text is its prefix's text and a dot, or nothing at the root, followed by a number sign. -/
theorem num_display_bytes {names : verified_arena.Arena (alloc.sync.Arc Str)} {pre : U32}
    {i : num_bigint.biguint.BigUint} {d : alloc.sync.Arc Str} {buf buf' : String}
    (h : env.format_num_display names pre i buf = Result.ok (d, buf')) :
    ∃ D, (pre = 0#u32 → bv d = 35 :: D) ∧
      (pre ≠ 0#u32 → ∃ p, arenaCell names pre.val = some p ∧ bv d = bv p ++ 46 :: 35 :: D) := by
  unfold env.format_num_display at h
  simp only [alloc.string.String.clear, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at h
  by_cases root : pre = 0#u32
  · simp only [root, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    peel h as ⟨text, htext⟩
    peel h as ⟨out, hout⟩
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨suffix, rfl⟩ := push_big_decimal_prefix htext
    refine ⟨sbv suffix, fun _ => ?_, fun contr => (contr root).elim⟩
    rw [bv_strOfString hout, sbv_append, sbv_push, sbv_empty,
      sbv_singleton_ascii (by decide : ('#' : Char).toNat < 128)]
    rfl
  · have nz : (pre != 0#u32) = true := by simpa using root
    simp only [nz, ↓reduceIte] at h
    peel h as ⟨p, hp⟩
    have hc := arenaCell_of_index (α := alloc.sync.Arc Str) hp
    rw [Layered.Terms.cast_usize_val] at hc
    unfold alloc.string.String.push_str at h
    simp only [Aeneas.Std.bind_assoc, bind_ok] at h
    peel h as ⟨left, hleft⟩
    peel h as ⟨text, htext⟩
    peel h as ⟨out, hout⟩
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨suffix, rfl⟩ := push_big_decimal_prefix htext
    refine ⟨sbv suffix, fun eq => (root eq).elim, fun _ => ⟨p, hc, ?_⟩⟩
    rw [bv_strOfString hout, sbv_append, sbv_push, sbv_push, sbv_append, sbv_empty,
      ← bv_stringOfStr hleft, sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128),
      sbv_singleton_ascii (by decide : ('#' : Char).toNat < 128)]
    simp

/-! ### Plain names and their display bytes -/

/-- The bytes of an ASCII component. -/
def cb (c : String) : List Nat := c.toList.map Char.toNat

/-- A component of a fixed spelling: nonempty ASCII without a dot or a number sign. -/
def PlainComp (c : String) : Prop := c.toList ≠ [] ∧ ∀ ch ∈ c.toList, ch.toNat < 128 ∧ ch ≠ '.' ∧ ch ≠ '#'

/-- A name of plain string components. -/
def PlainName : Lean.Name → Prop
  | .anonymous => True
  | .str p c => PlainName p ∧ PlainComp c
  | .num _ _ => False

/-- The display bytes of a plain name: its components joined by dots. -/
def joinBytes : Lean.Name → List Nat
  | .anonymous => []
  | .str p c => match p with
    | .anonymous => cb c
    | _ => joinBytes p ++ 46 :: cb c
  | .num _ _ => []

theorem cb_eq_sbv {c : String} (h : PlainComp c) : sbv c = cb c := sbv_ascii fun ch hc => (h.2 ch hc).1

theorem cb_lt {c : String} (h : PlainComp c) : ∀ x ∈ cb c, x < 128 := by
  intro x hx
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hx
  exact (h.2 ch hch).1

theorem cb_ne_dot {c : String} (h : PlainComp c) : 46 ∉ cb c := by
  intro hx
  obtain ⟨ch, hch, he⟩ := List.mem_map.mp hx
  exact (h.2 ch hch).2.1 (Char.toNat_inj.mp (he.trans (by decide)))

theorem cb_ne_hash {c : String} (h : PlainComp c) : 35 ∉ cb c := by
  intro hx
  obtain ⟨ch, hch, he⟩ := List.mem_map.mp hx
  exact (h.2 ch hch).2.2 (Char.toNat_inj.mp (he.trans (by decide)))

theorem cb_ne_nil {c : String} (h : PlainComp c) : cb c ≠ [] := by
  simpa [cb] using h.1

theorem joinBytes_str_anon (c : String) : joinBytes (.str .anonymous c) = cb c := rfl

theorem joinBytes_str {p : Lean.Name} (hp : p ≠ .anonymous) (c : String) :
    joinBytes (.str p c) = joinBytes p ++ 46 :: cb c := by
  cases p with
  | anonymous => exact absurd rfl hp
  | str _ _ => rfl
  | num _ _ => rfl

/-- The bytes of a plain name are ASCII. -/
theorem joinBytes_lt : ∀ {sp : Lean.Name}, PlainName sp → ∀ x ∈ joinBytes sp, x < 128
  | .anonymous, _ => by simp [joinBytes]
  | .str p c, ⟨hp, hc⟩ => by
    intro x hx
    by_cases hpa : p = .anonymous
    · subst hpa
      exact cb_lt hc x hx
    · rw [joinBytes_str hpa] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact joinBytes_lt hp x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · decide
        · exact cb_lt hc x hx
  | .num _ _, h => h.elim

/-- A plain name's bytes do not start with a number sign, nor does any segment after a dot. -/
theorem joinBytes_hash : ∀ {sp : Lean.Name}, PlainName sp → sp ≠ .anonymous →
    (joinBytes sp).head? ≠ some 35 ∧ ∀ X Y, joinBytes sp = X ++ 46 :: Y → Y.head? ≠ some 35
  | .anonymous, _, h => absurd rfl h
  | .str p c, ⟨hp, hc⟩, _ => by
    have hcb : (cb c).head? ≠ some 35 := fun he => cb_ne_hash hc (List.mem_of_head? he)
    by_cases hpa : p = .anonymous
    · subst hpa
      refine ⟨hcb, fun X Y he => ?_⟩
      have h46 : 46 ∈ joinBytes (.str .anonymous c) := by rw [he]; simp
      exact absurd h46 (cb_ne_dot hc)
    · rw [joinBytes_str hpa]
      obtain ⟨h1, h2⟩ := joinBytes_hash hp hpa
      refine ⟨?_, fun X Y he => ?_⟩
      · cases hj : joinBytes p with
        | nil => simp
        | cons y ys =>
          rw [hj] at h1
          simpa using h1
      · rcases List.append_eq_append_iff.mp he with ⟨Z, hX, hZ⟩ | ⟨Z, hX, hZ⟩
        · cases Z with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, true_and] at hZ
            rw [← hZ]
            exact hcb
          | cons z zs =>
            simp only [List.cons_append, List.cons.injEq] at hZ
            exact absurd (hZ.2 ▸ List.mem_append_right zs List.mem_cons_self) (cb_ne_dot hc)
        · cases Z with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, true_and] at hZ
            rw [hZ]
            exact hcb
          | cons z zs =>
            simp only [List.cons_append, List.cons.injEq] at hZ
            obtain ⟨rfl, rfl⟩ := hZ
            cases zs with
            | nil => simp
            | cons w ws => simpa using h2 X (w :: ws) hX
  | .num _ _, h, _ => h.elim

/-- Splitting at a dot after which no dot follows is unique. -/
theorem split_last_dot : ∀ (X Y A B : List Nat), 46 ∉ A → 46 ∉ B → X ++ 46 :: A = Y ++ 46 :: B → X = Y ∧ A = B
  | [], [], A, B, _, _, h => by simp only [List.nil_append, List.cons.injEq, true_and] at h; exact ⟨rfl, h⟩
  | [], y :: Y, A, B, hA, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ List.mem_append_right Y List.mem_cons_self) hA
  | x :: X, [], A, B, _, hB, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2.symm ▸ List.mem_append_right X List.mem_cons_self) hB
  | x :: X, y :: Y, A, B, hA, hB, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := split_last_dot X Y A B hA hB h.2
    exact ⟨by rw [h.1, h1], h2⟩

/-- `PlainComp` as a test. -/
def plainCompB (c : String) : Bool :=
  !c.toList.isEmpty && c.toList.all fun ch => decide (ch.toNat < 128) && ch != '.' && ch != '#'

/-- `PlainName` of a nonanonymous name as a test. -/
def plainNameB : Lean.Name → Bool
  | .anonymous => false
  | .str p c => (match p with | .anonymous => true | _ => plainNameB p) && plainCompB c
  | .num _ _ => false

theorem plainComp_of {c : String} (h : plainCompB c = true) : PlainComp c := by
  simp only [plainCompB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1, fun ch hch => ⟨(h.2 ch hch).1.1, (h.2 ch hch).1.2, (h.2 ch hch).2⟩⟩

theorem plainName_of : ∀ {sp : Lean.Name}, plainNameB sp = true → PlainName sp ∧ sp ≠ .anonymous
  | .anonymous, h => by simp [plainNameB] at h
  | .num _ _, h => by simp [plainNameB] at h
  | .str p c, h => by
    simp only [plainNameB, Bool.and_eq_true] at h
    refine ⟨⟨?_, plainComp_of h.2⟩, by simp⟩
    cases p with
    | anonymous => trivial
    | str _ _ => exact (plainName_of h.1).1
    | num _ _ => exact (plainName_of h.1).1

theorem fixed_plainB : fixedSpellings.all plainNameB = true := by
  decide

/-- Fixed spellings are plain. -/
theorem fixed_plain (sp : Lean.Name) (hsp : sp ∈ fixedSpellings) : PlainName sp ∧ sp ≠ .anonymous :=
  plainName_of (List.all_eq_true.mp fixed_plainB sp hsp)

/-! ### Slots, keys and displays -/

/-- Two slots holding the same key are the same slot. -/
theorem slot_of_key {ev : env.Environment} (hnt : NameTablesOK ev) {i j : Nat} {k : env.NameKey}
    (hi : arenaCell ev.name_keys i = some k) (hj : arenaCell ev.name_keys j = some k) : i = j := by
  obtain ⟨a, ha, hga⟩ := hnt.2.2.2.2.2.2.2.1 i k hi
  obtain ⟨b, hb, hgb⟩ := hnt.2.2.2.2.2.2.2.1 j k hj
  rw [hga] at hgb
  cases Option.some.inj (Result.ok_injective hgb)
  omega

theorem root_slot {ev : env.Environment} (hnt : NameTablesOK ev) {i : Nat}
    (hi : arenaCell ev.name_keys i = some .Root) : i = 0 :=
  slot_of_key hnt hi hnt.2.2.2.1

/-- The slot `0` denotes only the anonymous name. -/
theorem denotes_zero {ev : env.Environment} (hnt : NameTablesOK ev) {m : Lean.Name}
    (h : NameKeyDenotes (arenaCell ev.name_keys) 0#u32 m) : m = .anonymous := by
  cases h with
  | root _ => rfl
  | str hk _ _ => rw [show (0#u32).val = 0 from rfl, hnt.2.2.2.1] at hk; cases hk
  | num hk _ => rw [show (0#u32).val = 0 from rfl, hnt.2.2.2.1] at hk; cases hk

/-- Only the slot `0` denotes the anonymous name. -/
theorem denotes_anonymous {ev : env.Environment} (hnt : NameTablesOK ev) {n : U32}
    (h : NameKeyDenotes (arenaCell ev.name_keys) n .anonymous) : n.val = 0 := by
  cases h with
  | root hk => exact root_slot hnt hk

theorem denotes_inj_aux {ev : env.Environment} (hnt : NameTablesOK ev) {m : U32} {sp : Lean.Name}
    (hm : NameKeyDenotes (arenaCell ev.name_keys) m sp) :
    ∀ {n : U32} {sp' : Lean.Name}, NameKeyDenotes (arenaCell ev.name_keys) n sp' → sp = sp' → m = n := by
  induction hm with
  | root hk =>
    intro n sp' hn he
    cases hn with
    | root hk' => exact UScalar.eq_of_val_eq (slot_of_key hnt hk hk')
    | str _ _ _ => cases he
    | num _ _ => cases he
  | str hk hu hp ih =>
    intro n sp' hn he
    cases hn with
    | root _ => cases he
    | str hk' hu' hp' =>
      obtain ⟨hmm, hstr⟩ := Lean.Name.str.inj he
      subst hstr
      have hpp := ih hp' hmm
      subst hpp
      have hss := strToUTF8_inj hu hu'
      subst hss
      exact UScalar.eq_of_val_eq (slot_of_key hnt hk hk')
    | num _ _ => cases he
  | @num n p k m hk hp ih =>
    intro n' sp' hn he
    cases hn with
    | root _ => cases he
    | str _ _ _ => cases he
    | @num _ p' k' m' hk' hp' =>
      obtain ⟨hmm, hkv⟩ := Lean.Name.num.inj he
      have hpp := ih hp' hmm
      subst hpp
      have hkk : k = k' := by
        cases k; cases k'
        simp only at hkv
        rw [hkv]
      subst hkk
      exact UScalar.eq_of_val_eq (slot_of_key hnt hk hk')

/-- Structural decoding is injective on slots. -/
theorem denotes_inj {ev : env.Environment} (hnt : NameTablesOK ev) {m n : U32} {sp : Lean.Name}
    (hm : NameKeyDenotes (arenaCell ev.name_keys) m sp) (hn : NameKeyDenotes (arenaCell ev.name_keys) n sp) :
    m = n :=
  denotes_inj_aux hnt hm hn rfl

/-- The text of a slot denoting a plain name is its components joined by dots. -/
theorem denotes_display {ev : env.Environment} (hnt : NameTablesOK ev) {n : U32} {sp : Lean.Name}
    (hd : NameKeyDenotes (arenaCell ev.name_keys) n sp) (hp : PlainName sp) (hne : sp ≠ .anonymous) :
    ∃ q, arenaCell ev.names n.val = some q ∧ bv q = joinBytes sp := by
  induction hd with
  | root _ => exact absurd rfl hne
  | @str n p s str m hk hu hpd ih =>
    obtain ⟨hpm, hc⟩ := hp
    have hn0 : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with h0 | h0
      · rw [h0, hnt.2.2.2.1] at hk; cases hk
      · exact h0
    obtain ⟨d, hkd, hcell⟩ := hnt.2.2.2.2.2.2.2.2 n.val _ hn0 hk
    refine ⟨d, hcell, ?_⟩
    have hsb : bv s = cb str := (strToUTF8_bytes hu).trans (cb_eq_sbv hc)
    simp only [keyDisplay] at hkd
    obtain ⟨⟨d', buf⟩, hd', hkd⟩ := bind_eq_ok hkd
    cases Option.some.inj (Result.ok_injective hkd)
    obtain ⟨e, he⟩ := str_display_scan hd'
    have hef : e = false := by
      refine needs_escape_plain he (fun h0 => cb_ne_nil hc (by rw [← hsb, bv, h0]; rfl)) (fun x hx => ?_)
        (fun x hx => ?_)
      · have hx' : x.val ∈ (bv s).head? := by simp [bv, hx]
        rw [hsb] at hx'
        exact fun h35 => cb_ne_hash hc (List.mem_of_head? (by rw [← h35]; simpa using hx'))
      · have hxm : x.val ∈ cb str := hsb ▸ List.mem_map_of_mem hx
        exact ⟨fun h46 => cb_ne_dot hc (h46 ▸ hxm), fun h194 => by have := cb_lt hc _ hxm; omega⟩
    subst hef
    by_cases hp0 : p = 0#u32
    · subst hp0
      have hm := denotes_zero hnt hpd
      subst hm
      rw [str_display_root_plain he hd', joinBytes_str_anon]
      exact hsb
    · have hma : m ≠ .anonymous := fun hm => by
        subst hm
        exact hp0 (UScalar.eq_of_val_eq (by simpa using denotes_anonymous hnt hpd))
      obtain ⟨pp, hpp, hb⟩ := str_display_bytes hp0 he hd'
      obtain ⟨q', hq', hbq'⟩ := ih hpm hma
      rw [hpp] at hq'
      cases Option.some.inj hq'
      rw [hb, hbq', hsb, joinBytes_str hma]
  | num _ _ _ => exact hp.elim

/-- A slot whose text is a plain name's display denotes that name. -/
theorem display_denotes {ev : env.Environment} (hnt : NameTablesOK ev) :
    ∀ {sp : Lean.Name}, PlainName sp → sp ≠ .anonymous → ∀ {m : U32} {q : alloc.sync.Arc Str},
      arenaCell ev.names m.val = some q → bv q = joinBytes sp → NameKeyDenotes (arenaCell ev.name_keys) m sp
  | .anonymous, _, hne, _, _, _, _ => absurd rfl hne
  | .num _ _, h, _, _, _, _, _ => h.elim
  | .str p c, ⟨hpp, hc⟩, _, m, q, hq, hb => by
    have hjne : joinBytes (.str p c) ≠ [] := by
      by_cases hpa : p = .anonymous
      · subst hpa; exact cb_ne_nil hc
      · rw [joinBytes_str hpa]; simp
    have hlt : m.val < arenaLen ev.name_keys := hnt.2.2.1 ▸ hnt.1.some_lt hq
    obtain ⟨k, hk⟩ := arenaCell_of_lt hnt.2.1 hlt
    rcases Nat.eq_zero_or_pos m.val with hm0 | hm0
    · rw [hm0, hnt.2.2.2.2.1] at hq
      cases Option.some.inj hq
      have h0 : bv (toStr "") = [] := by
        rw [bv, toStr_ascii (lit_fits _ (by decide)) (by simp)]
        simp
      exact absurd (hb.symm.trans h0) hjne
    obtain ⟨d, hkd, hcell⟩ := hnt.2.2.2.2.2.2.2.2 m.val k hm0 hk
    rw [hq] at hcell
    cases Option.some.inj hcell
    have hlt128 := joinBytes_lt (sp := .str p c) ⟨hpp, hc⟩
    obtain ⟨hh1, hh2⟩ := joinBytes_hash (sp := .str p c) ⟨hpp, hc⟩ (by simp)
    cases k with
    | Root => exact absurd (root_slot hnt hk) (by omega)
    | Num p' i1 =>
      simp only [keyDisplay] at hkd
      obtain ⟨⟨d', buf⟩, hd', hkd⟩ := bind_eq_ok hkd
      cases Option.some.inj (Result.ok_injective hkd)
      obtain ⟨D, atRoot, aboveRoot⟩ := num_display_bytes hd'
      by_cases hp0 : p' = 0#u32
      · exact absurd (show (joinBytes (.str p c)).head? = some 35 by rw [← hb, atRoot hp0]; rfl) hh1
      · obtain ⟨pp, _, hbd⟩ := aboveRoot hp0
        exact absurd (show (35 :: D).head? = some 35 from rfl) (hh2 _ _ (hb.symm.trans hbd))
    | Str p' s =>
      simp only [keyDisplay] at hkd
      obtain ⟨⟨d', buf⟩, hd', hkd⟩ := bind_eq_ok hkd
      cases Option.some.inj (Result.ok_injective hkd)
      obtain ⟨e, he⟩ := str_display_scan hd'
      cases e with
      | true =>
        have := hlt128 194 (hb ▸ str_display_escaped he hd')
        omega
      | false =>
        obtain ⟨_, _, hdot⟩ := needs_escape_false he
        have hsdot : 46 ∉ bv s := fun h46 => by
          obtain ⟨x, hx, hxv⟩ := List.mem_map.mp h46
          exact hdot x hx hxv
        by_cases hpa : p = .anonymous
        · subst hpa
          rw [joinBytes_str_anon] at hb
          by_cases hp0 : p' = 0#u32
          · subst hp0
            rw [str_display_root_plain he hd'] at hb
            refine .str hk (strToUTF8_of_bytes (hb.trans (cb_eq_sbv hc).symm)) (.root hnt.2.2.2.1)
          · obtain ⟨pp, _, hbd⟩ := str_display_bytes hp0 he hd'
            exact absurd (hb ▸ hbd ▸ List.mem_append_right _ List.mem_cons_self) (cb_ne_dot hc)
        · rw [joinBytes_str hpa] at hb
          by_cases hp0 : p' = 0#u32
          · subst hp0
            rw [str_display_root_plain he hd'] at hb
            exact absurd (hb ▸ List.mem_append_right _ List.mem_cons_self) hsdot
          · obtain ⟨pp, hpp', hbd⟩ := str_display_bytes hp0 he hd'
            obtain ⟨hX, hA⟩ := split_last_dot _ _ _ _ hsdot (cb_ne_dot hc) (hbd.symm.trans hb)
            exact .str hk (strToUTF8_of_bytes (hA.trans (cb_eq_sbv hc).symm))
              (display_denotes hnt hpp hpa hpp' hX)

/-- A fixed spelling's slot is the slot its text maps to. -/
theorem spelling_of_mapped {ev : env.Environment} (hnt : NameTablesOK ev) {sp : Lean.Name}
    (hsp : sp ∈ fixedSpellings) {n m : U32} {q : alloc.sync.Arc Str}
    (hd : NameKeyDenotes (arenaCell ev.name_keys) n sp) (hq : arenaCell ev.names n.val = some q)
    (hm : nameGet ev q = Result.ok (some m)) : m = n := by
  obtain ⟨hpl, hne⟩ := fixed_plain sp hsp
  obtain ⟨q', hq', hb⟩ := denotes_display hnt hd hpl hne
  rw [hq] at hq'
  cases Option.some.inj hq'
  exact denotes_inj hnt (display_denotes hnt hpl hne (hnt.2.2.2.2.2.1 q m hm) hb) hd


end Layered.Session
