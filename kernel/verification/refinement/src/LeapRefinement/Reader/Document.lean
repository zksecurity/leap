module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.JsonString
public import LeapRefinement.Reader.JsonObject
public import LeapRefinement.Reader.Records
public import LeapRefinement.Reader.JsonNumber

/-!
# Extracted JSON Document Parser Invariants and Record-Decoding Composition

Proves whole-document parser invariants for the mutually recursive extracted functions
`Kernel.json.Document.{value, array_loop, array, object_loop, object}` and their top-level
entry point `Kernel.json.Document.parse`, directly against the extracted `Kernel.Funs` bodies
(no axioms beyond the extraction boundary, no opaque fast-path assumptions):

- **String scanner bridge (`json_string_ok_scannedStringAt`)**: connects any successful
  `Kernel.json.string` call at an opening `'"'` byte in valid UTF-8 input (`text.val =
  bytesOfChars textCs`) with length `< U32.max` to `ScannedStringAt`.
- **Helper inversions (`json_document_push_ok_inv`, `json_document_close_ok_inv`,
  `json_document_literal_ok_inv`)**: exact output and extension specifications for `Document.push`,
  `Document.close` (draining `stack[base..]` into `links`), and `Document.literal`.
- **Mutual parser soundness (`json_document_value_ok_wf`)**: by strong induction on remaining
  input bytes `text.val.length - cursor.val` across `array`, `object`, `value`, `array_loop`,
  and `object_loop`, establishes `DocumentWF text doc'` together with append-only `items`/`links`
  monotonicity, stack preservation, and relative linear byte-budget bounds
  (`items'.len + cursor ≤ items.len + cursor'`,
  `(links'.len + stack'.len) + cursor + 1 ≤ (links.len + stack.len) + cursor'`, implying
  `items'.len ≤ cursor'` and `links'.len + stack'.len < cursor'` from an empty document) for
  every value, array, and object installed during parsing—including pairwise-distinct decoded
  object keys (`Nodup`) from `Kernel.json.Document.reject_duplicate_keys` and exact
  `Kernel.json.number` scanner witnesses plus `NumberSliceAt` and `JsonNumberGrammar` for every
  installed `Item.Number`.
- **Top-level `Document.parse` invariants (`json_document_parse_ok_wf`)**: retains the strict
  consumed-record bound `text.val.length < U32.max` and establishes `DocumentWF text doc1` for
  every value reachable from a successful `Kernel.json.Document.parse`, yielding `ObjectMembersWF`
  (with `Nodup` decoded keys) vs `NonObjectWF` dichotomy, `ValueScannedString` on strings, and
  `NumberSliceAt` / `CanonicalNatDigits` / `ValueNaturalDigits` / `Kernel.ingest.index` on numbers.
- **Premise-free composition with `Reader.Records`**: discharges all `ObjectMembersWF`,
  `NonObjectWF`, `ValueScannedString`, and `ValueNaturalDigits` premises on
  `ingest_decode_name_str_sound`, `ingest_decode_strVal_sound`, `parse_input_record_rejects_non_object`,
  and `parse_metadata_rejects_non_object` directly from UTF-8 input and `Kernel.ingest.decode` /
  `Kernel.json.Document.parse` success, plus concrete end-to-end `toStr` controls.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Low-Level Helpers (UTF-8 Split, `push`, `close`, `literal`, Arithmetic) -/

private theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by
  simp [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]

private theorem usize_max_val (w64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, w64]

private theorem usize_wrapping_add_eq (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val + b.val < 2 ^ 64) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hbits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  simp only [Std.Usize.wrapping_add, UScalar.wrapping_add, UScalar.val,
    BitVec.toNat_add, hbits]
  exact Nat.mod_eq_of_lt h

private theorem usize_wrapping_add_one (w64 : System.Platform.numBits = 64)
    (a : Std.Usize) (h : a.val + 1 < 2 ^ 64) :
    (Std.Usize.wrapping_add a 1#usize).val = a.val + 1 :=
  usize_wrapping_add_eq w64 a 1#usize h

private theorem usize_wrapping_sub_val (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have hbits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have ha : a.val < 2 ^ 64 := by have := a.hBounds; rw [hbits] at this; exact this
  simp only [Std.Usize.wrapping_sub, UScalar.wrapping_sub, UScalar.val,
    BitVec.toNat_sub, hbits]
  have hmod : (2 ^ 64 - b.val + a.val) % 2 ^ 64 = a.val - b.val := by
    have : 2 ^ 64 - b.val + a.val = 2 ^ 64 + (a.val - b.val) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact hmod

private theorem u32_wrapping_sub_val (a b : Std.U32) (h : b.val ≤ a.val) :
    (Std.U32.wrapping_sub a b).val = a.val - b.val := by
  have hbits : UScalarTy.U32.numBits = 32 := UScalarTy.U32_numBits_eq
  have ha : a.bv.toNat < 2 ^ 32 := by have := a.hBounds; rw [hbits] at this; exact this
  have hb : b.bv.toNat ≤ a.bv.toNat := h
  simp only [Std.U32.wrapping_sub, UScalar.wrapping_sub, UScalar.val,
    BitVec.toNat_sub, hbits]
  have : 2 ^ 32 - b.bv.toNat + a.bv.toNat = 2 ^ 32 + (a.bv.toNat - b.bv.toNat) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem usize_cast_u32_eq (x : Std.Usize) (h : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt h

private theorem u32_cast_usize_eq (w64 : System.Platform.numBits = 64) (x : Std.U32) :
    (UScalar.cast .Usize x).val = x.val := by
  have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  simp only [UScalar.cast_val_eq, hnum]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_div_two_eq (x : Std.U32) :
    ∃ q : Std.U32, (x / 2#u32 : Result Std.U32) = Result.ok q ∧ q.val = x.val / 2 := by
  refine ⟨UScalar.ofNatCore (x.val / 2) (by
    have := x.hBounds; simp [UScalarTy.U32_numBits_eq] at this ⊢; omega), ?_, rfl⟩
  simp [HDiv.hDiv, UScalar.div]
  rfl

private theorem str_get_usize_eq (s : Str) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s i =
      .ok s.val[i.val]? :=
  slice_get_usize_eq s i

private theorem option_u8_eq_some' (o : Option Std.U8) (c : Std.U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some c) =
      .ok (o == some c) := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq
    core.cmp.PartialEqShared core.cmp.impls.PartialEqShared.eq core.cmp.PartialEqU8
  cases o with
  | none => rfl
  | some b =>
    dsimp only
    unfold core.cmp.impls.PartialEqU8.eq liftFun2
    congr 1
    change decide (b = c) = (b == c)
    by_cases h : b = c
    · subst h; simp
    · simp [h, beq_false_of_ne h]

private theorem option_u8_ne_some (o : Option Std.U8) (c : Std.U8) :
    core.cmp.PartialEq.ne.trait_default
      (Kernel.core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared core.cmp.PartialEqU8)) o (some c) =
      .ok (!(o == some c)) := by
  have hspec := core.cmp.PartialEq.ne.trait_default.spec
    (Kernel.core.option.Option.Insts.CoreCmpPartialEqOption
      (core.cmp.PartialEqShared core.cmp.PartialEqU8)) o (some c) (by
    change WP.spec (core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some c)) _
    rw [option_u8_eq_some', WP.spec_ok]
    simp)
  cases hne : core.cmp.PartialEq.ne.trait_default
      (Kernel.core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared core.cmp.PartialEqU8)) o (some c) using Result.cases with
  | ret b =>
    rw [hne, WP.spec_ok] at hspec
    congr 1
    cases hb : (o == some c)
    · have hneq : o ≠ some c := by intro h; subst h; simp at hb
      exact hspec.mpr hneq
    · have heq : o = some c := by simpa using hb
      cases b with
      | false => rfl
      | true => exact absurd heq (hspec.mp rfl)
  | vis i k =>
    rw [hne] at hspec
    exact ((WP.spec_vis i k).mp hspec).elim
  | div =>
    rw [hne] at hspec
    exact (WP.spec_div.mp hspec).elim

/-- Split a UTF-8 character list `cs` at any byte offset `i` pointing to an ASCII byte `< 0x80`. -/
theorem bytesOfChars_split_at_ascii :
    ∀ (cs : List Char) (i : Nat) (b : Std.U8),
      (bytesOfChars cs)[i]? = some b →
      b.val < 0x80 →
      ∃ pre after : List Char,
        cs = pre ++ Char.ofNat b.val :: after ∧
        (bytesOfChars pre).length = i ∧
        (bytesOfChars cs).drop i = bytesOfChars (Char.ofNat b.val :: after)
  | [], i, b, hi, _ => by simp [bytesOfChars] at hi
  | c :: rest, i, b, hi, hascii => by
    rw [bytesOfChars_cons] at hi
    by_cases hc : c.toNat < 0x80
    · rw [bytesOfChars_ascii hc] at hi
      cases i with
      | zero =>
        simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        have hch : Char.ofNat (U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega)).val = c := by
          have hval : (U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega)).val = c.toNat := rfl
          rw [hval, Char.ofNat_toNat]
        refine ⟨[], rest, by simp, rfl, by simp⟩
      | succ i' =>
        simp only [List.singleton_append, List.getElem?_cons_succ] at hi
        obtain ⟨pre, after, hrest, hplen, hdrop⟩ :=
          bytesOfChars_split_at_ascii rest i' b hi hascii
        refine ⟨c :: pre, after, by simp [hrest], ?_, ?_⟩
        · rw [bytesOfChars_cons, bytesOfChars_ascii hc, List.length_append]
          simp [hplen]; omega
        · rw [bytesOfChars_cons, bytesOfChars_ascii hc, List.singleton_append,
            List.drop_succ_cons]
          exact hdrop
    · have hge80 := bytesOfChars_nonAscii_mem (c := c) (by omega)
      have hge_len : (bytesOfChars [c]).length ≤ i := by
        by_contra hlt
        have hlt' : i < (bytesOfChars [c]).length := by omega
        rw [List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt'] at hi
        have heq := Option.some.inj hi
        have := hge80 b (heq ▸ List.getElem_mem hlt')
        omega
      rw [List.getElem?_append_right hge_len] at hi
      obtain ⟨pre, after, hrest, hplen, hdrop⟩ :=
        bytesOfChars_split_at_ascii rest (i - (bytesOfChars [c]).length) b hi hascii
      refine ⟨c :: pre, after, by simp [hrest], ?_, ?_⟩
      · rw [bytesOfChars_cons, List.length_append]; omega
      · rw [bytesOfChars_cons, List.drop_append]
        have hdrop0 : List.drop i (bytesOfChars [c]) = [] := List.drop_eq_nil_of_le hge_len
        rw [hdrop0, List.nil_append]
        exact hdrop

/-- Bridge from a successful `Kernel.json.string` call at a `'"'` byte in valid UTF-8 input to
`ScannedStringAt` and strict cursor advance (`cursor + 2 ≤ cursor' ≤ text.val.length`). -/
theorem json_string_ok_scannedStringAt
    {text : Str} {textCs : List Char}
    (hutf8 : text.val = bytesOfChars textCs)
    (hlen : text.val.length < U32.max)
    {cursor cursor' : Std.Usize} {s e : Std.U32} {esc : Bool}
    (hquote : text.val[cursor.val]? = some 34#u8)
    (hok : Kernel.json.string text cursor = .ok (.Ok (s, e, esc), cursor')) :
    cursor.val + 2 ≤ cursor'.val ∧
    cursor'.val ≤ text.val.length ∧
    ∃ out : List Char, ScannedStringAt text (.String s e esc) out := by
  have hquote' : (bytesOfChars textCs)[cursor.val]? = some 34#u8 := hutf8 ▸ hquote
  obtain ⟨pre0, after, hcs, hpre0_len, hdrop_q⟩ :=
    bytesOfChars_split_at_ascii textCs cursor.val 34#u8 hquote' (by decide)
  have hch34 : Char.ofNat (34#u8).val = '"' := by decide
  rw [hch34] at hcs hdrop_q
  have hdrop : text.val.drop cursor.val = bytesOfChars ('"' :: after) := hutf8.symm ▸ hdrop_q
  obtain ⟨raw, out, rest, hafter, hrel, _, hs_val, he_val, hcur'_val, _, hdrop'⟩ :=
    json_string_sound text cursor (by omega) after hdrop hok
  have hcur'_le : cursor'.val ≤ text.val.length := by
    have h1 := congrArg List.length hdrop
    have hqlen : (bytesOfChars ['"']).length = 1 := by decide
    have hqrest : (bytesOfChars ('"' :: rest)).length = 1 + (bytesOfChars rest).length := by
      rw [bytesOfChars_cons, List.length_append, hqlen]
    rw [List.length_drop, hafter, bytesOfChars_cons, bytesOfChars_append,
      List.length_append, List.length_append, hqlen, hqrest] at h1
    have hcur_le : cursor.val ≤ text.val.length := by
      by_contra hgt
      rw [List.getElem?_eq_none (by omega)] at hquote; cases hquote
    omega
  refine ⟨by omega, hcur'_le, out, s, e, esc, pre0 ++ ['"'], raw, '"' :: rest, rfl, ?_, ?_, ?_, hrel⟩
  · rw [hutf8, hcs, hafter]
    simp [List.append_assoc]
  · rw [bytesOfChars_append, List.length_append, hpre0_len]
    have hqlen : (bytesOfChars ['"']).length = 1 := by decide
    omega
  · rw [bytesOfChars_append, bytesOfChars_append, List.length_append, List.length_append, hpre0_len]
    have hqlen : (bytesOfChars ['"']).length = 1 := by decide
    omega

/-- Inversion of `alloc.vec.Vec.push`: any `.ok v'` return appends `[x]` to `v.val`. -/
theorem vec_push_ok_spec {T : Type _} {v v' : alloc.vec.Vec T} {x : T}
    (hok : alloc.vec.Vec.push v x = .ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at hok
  dsimp only at hok
  split at hok
  · have := Result.ok_injective hok
    subst this
    simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.concat_eq_append]
  · change Result.vis _ _ = Result.ok v' at hok
    exact (vis_not_ok hok).elim

/-- Inversion of `Kernel.json.Document.push` when `self.items.val.length < U32.max`. -/
theorem json_document_push_ok_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.json.Document} {item : Kernel.json.Item} {idx : Std.U32}
    (hlen : self.items.val.length < U32.max)
    (hok : Kernel.json.Document.push self item = .ok (idx, self')) :
    self'.items.val = self.items.val ++ [item] ∧
    self'.links = self.links ∧
    self'.stack = self.stack ∧
    idx.val = self.items.val.length := by
  unfold Kernel.json.Document.push at hok
  obtain ⟨v, hv, hok⟩ := bind_eq_ok hok
  have hv_val := vec_push_ok_spec hv
  dsimp only [lift] at hok
  rw [Std.bind_ok, Std.bind_ok] at hok
  have heq := Result.ok_injective hok
  cases heq
  have hv_len : (alloc.vec.Vec.len v).val = self.items.val.length + 1 := by
    simp [alloc.vec.Vec.len, hv_val]
  have hsub := usize_wrapping_sub_val w64 (alloc.vec.Vec.len v) 1#usize (by
    rw [hv_len]; exact Nat.le_add_left 1 _)
  have hsub_val : (Std.Usize.wrapping_sub (alloc.vec.Vec.len v) 1#usize).val =
      self.items.val.length := by
    rw [hsub, hv_len]; rfl
  have hcast := usize_cast_u32_eq (Std.Usize.wrapping_sub (alloc.vec.Vec.len v) 1#usize)
    (by rw [hsub_val]; have := u32_max_val; omega)
  exact ⟨hv_val, rfl, rfl, by rw [hcast, hsub_val]⟩

private theorem extendLoop_drain_ok_spec :
    ∀ (rem : List Std.U32) (acc out : alloc.vec.Vec Std.U32),
      StdModel.extendLoop (StdModel.drainIterator Std.U32 alloc.alloc.Global)
        ({ remaining := rem } : alloc.vec.drain.Drain Std.U32 alloc.alloc.Global) acc = .ok out →
      out.val = acc.val ++ rem
  | [], acc, out, hok => by
    rw [StdModel.extendLoop.eq_def] at hok
    have hnext : (StdModel.drainIterator Std.U32 alloc.alloc.Global).next
        ({ remaining := [] } : alloc.vec.drain.Drain Std.U32 alloc.alloc.Global) =
        .ok (none, { remaining := [] }) := rfl
    rw [hnext, Std.bind_ok] at hok
    have := Result.ok_injective hok
    subst this
    simp
  | x :: xs, acc, out, hok => by
    rw [StdModel.extendLoop.eq_def] at hok
    have hnext : (StdModel.drainIterator Std.U32 alloc.alloc.Global).next
        ({ remaining := x :: xs } : alloc.vec.drain.Drain Std.U32 alloc.alloc.Global) =
        .ok (some x, { remaining := xs }) := rfl
    rw [hnext, Std.bind_ok] at hok
    obtain ⟨acc1, hpush, hrec⟩ := bind_eq_ok hok
    have hacc1 := vec_push_ok_spec hpush
    have hih := extendLoop_drain_ok_spec xs acc1 out hrec
    rw [hih, hacc1, List.append_assoc]
    rfl

/-- Inversion of `Kernel.json.Document.close`: drains `self.stack[base..]` onto the end of
`self.links`, restores `self.stack` to `self.stack.take base`, and returns `(oldLinksLen, drainedLen)`. -/
theorem json_document_close_ok_inv
    {self self1 : Kernel.json.Document} {base : Std.Usize} {first len : Std.U32}
    (hbase : base.val ≤ self.stack.val.length)
    (hbound : self.links.val.length + self.stack.val.length < U32.max)
    (hok : Kernel.json.Document.close self base = .ok ((first, len), self1)) :
    self1.items = self.items ∧
    self1.links.val = self.links.val ++ self.stack.val.drop base.val ∧
    self1.stack.val = self.stack.val.take base.val ∧
    first.val = self.links.val.length ∧
    len.val = self.stack.val.length - base.val := by
  unfold Kernel.json.Document.close at hok
  dsimp only [lift] at hok
  rw [Std.bind_ok] at hok
  obtain ⟨⟨d, v⟩, hdrain, hok⟩ := bind_eq_ok hok
  obtain ⟨v1, hext, hok⟩ := bind_eq_ok hok
  rw [Std.bind_ok, Std.bind_ok] at hok
  have heq := Result.ok_injective hok
  cases heq
  -- Invert `Vec.drain` on `RangeFrom { start := base }`
  unfold alloc.vec.Vec.drain at hdrain
  simp only [core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound,
    Std.bind_ok] at hdrain
  have hcond : base.val ≤ (alloc.vec.Vec.len self.stack).val ∧
      (alloc.vec.Vec.len self.stack).val ≤ self.stack.val.length := by
    simp only [alloc.vec.Vec.len]; exact ⟨hbase, Nat.le_refl _⟩
  rw [dite_eq_left hcond] at hdrain
  have hdrain_eq := Result.ok_injective hdrain
  cases hdrain_eq
  have hd_eq : ({ remaining := (self.stack.val.take (alloc.vec.Vec.len self.stack).val).drop base.val } :
      alloc.vec.drain.Drain Std.U32 alloc.alloc.Global) =
      { remaining := self.stack.val.drop base.val } := by
    have hslen : (alloc.vec.Vec.len self.stack).val = self.stack.val.length := rfl
    rw [hslen, List.take_length]
  have hv_val :
      (alloc.vec.Vec.from
        (self.stack.val.take base.val ++ self.stack.val.drop (alloc.vec.Vec.len self.stack).val)
        (by have := self.stack.property; simp only [List.length_append, List.length_take, List.length_drop]; omega)).val =
      self.stack.val.take base.val := by
    simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
    have hslen : (alloc.vec.Vec.len self.stack).val = self.stack.val.length := rfl
    change List.take base.val self.stack.val ++
        List.drop (alloc.vec.Vec.len self.stack).val self.stack.val =
      List.take base.val self.stack.val
    rw [hslen, List.drop_length, List.append_nil]
  -- Invert `Vec.extend`
  unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
    core.iter.traits.collect.IntoIterator.Blanket
    core.iter.traits.collect.IntoIterator.Blanket.into_iter at hext
  dsimp only at hext
  rw [Std.bind_ok, hd_eq] at hext
  have hv1_val : v1.val = self.links.val ++ self.stack.val.drop base.val := by
    have hext' : StdModel.extendLoop (StdModel.drainIterator Std.U32 alloc.alloc.Global)
        { remaining := self.stack.val.drop base.val } self.links = .ok v1 := hext
    exact extendLoop_drain_ok_spec (self.stack.val.drop base.val) self.links v1 hext'
  have hu32 := u32_max_val
  have hfirst_val : (UScalar.cast .U32 (alloc.vec.Vec.len self.links)).val =
      self.links.val.length :=
    usize_cast_u32_eq (alloc.vec.Vec.len self.links) (by
      change self.links.val.length < 2 ^ 32; omega)
  have hv1_len : (alloc.vec.Vec.len v1).val =
      self.links.val.length + (self.stack.val.length - base.val) := by
    change v1.val.length = self.links.val.length + (self.stack.val.length - base.val)
    simp [hv1_val, List.length_append, List.length_drop]
  have hi2_val : (UScalar.cast .U32 (alloc.vec.Vec.len v1)).val =
      self.links.val.length + (self.stack.val.length - base.val) := by
    rw [usize_cast_u32_eq (alloc.vec.Vec.len v1) (by rw [hv1_len]; omega), hv1_len]
  have hlen_val :
      (Std.U32.wrapping_sub (UScalar.cast .U32 (alloc.vec.Vec.len v1))
        (UScalar.cast .U32 (alloc.vec.Vec.len self.links))).val =
      self.stack.val.length - base.val := by
    rw [u32_wrapping_sub_val _ _ (by rw [hi2_val, hfirst_val]; omega), hi2_val, hfirst_val]
    omega
  exact ⟨rfl, hv1_val, hv_val, hfirst_val, hlen_val⟩

/-- Inversion of `Kernel.json.Document.literal` on `.Ok idx`: advances `cursor` by `word.val.length`
without exceeding `bytes.val.length` and pushes `item`. -/
theorem json_document_literal_ok_inv (w64 : System.Platform.numBits = 64)
    {self self1 : Kernel.json.Document} {bytes word : Slice Std.U8}
    {cursor cursor1 : Std.Usize} {item : Kernel.json.Item} {idx : Std.U32}
    (hlen : bytes.val.length < U32.max)
    (hcur : cursor.val ≤ bytes.val.length)
    (hitems : self.items.val.length < U32.max)
    (hok : Kernel.json.Document.literal self bytes cursor word item =
      .ok (.Ok idx, self1, cursor1)) :
    cursor1.val = cursor.val + word.val.length ∧
    cursor1.val ≤ bytes.val.length ∧
    self1.items.val = self.items.val ++ [item] ∧
    self1.links = self.links ∧
    self1.stack = self.stack ∧
    idx.val = self.items.val.length := by
  unfold Kernel.json.Document.literal at hok
  obtain ⟨s, hs, hok⟩ := bind_eq_ok hok
  obtain ⟨b, hb, hok⟩ := bind_eq_ok hok
  have hs_val : s.val = bytes.val.drop cursor.val := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
      core.slice.index.SliceIndexRangeFromUsizeSlice.index at hs
    dsimp only at hs
    have hle : cursor.val ≤ bytes.length := by
      change cursor.val ≤ bytes.val.length; exact hcur
    rw [ite_eq_left hle] at hs
    have heq := Result.ok_injective hs
    rw [← heq]
    simp [Slice.drop, Slice.from_val]
  cases b with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hok
    obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    cases Result.ok_injective hok
  | true =>
    rw [ite_eq_left rfl] at hok
    dsimp only [lift] at hok
    rw [Std.bind_ok] at hok
    obtain ⟨⟨i1, self1'⟩, hpush, hok⟩ := bind_eq_ok hok
    have heq := Result.ok_injective hok
    cases heq
    have hw_le : word.val.length ≤ s.val.length := by
      unfold core.slice.Slice.starts_with at hb
      by_contra hgt
      rw [ite_eq_right hgt] at hb
      cases Result.ok_injective hb
    have hcur1_le : cursor.val + word.val.length ≤ bytes.val.length := by
      rw [hs_val, List.length_drop] at hw_le; omega
    have hadd := usize_wrapping_add_eq w64 cursor (Slice.len word) (by
      have := u32_max_val; change cursor.val + word.val.length < 2 ^ 64; omega)
    have hadd' : (Std.Usize.wrapping_add cursor (Slice.len word)).val =
        cursor.val + word.val.length := hadd
    obtain ⟨hi, hl, hst, hidx⟩ := json_document_push_ok_inv w64 hitems hpush
    exact ⟨hadd', by omega, hi, hl, hst, hidx⟩

/-! ## Section 2: `DocumentWF`, Stack Invariants, and Monotonicity -/

/-- Well-formedness of a single installed `Kernel.json.Item` inside `doc` for UTF-8 `text`.
Every installed `Item.Number` carries its `Kernel.json.number` scanner witness together with
`NumberSliceAt`, non-emptiness, and `JsonNumberGrammar`; every installed `Item.String` carries
`ScannedStringAt`; every installed `Item.Object` carries pairwise-distinct decoded keys (`Nodup`)
and in-bounds value indices. -/
def ItemWF (text : Str) (doc : Kernel.json.Document) : Kernel.json.Item → Prop
  | .Null => True
  | .Bool _ => True
  | .Number s e =>
    ∃ (c c' : Std.Usize) (raw : List Std.U8),
      c.val = s.val ∧
      c'.val = e.val ∧
      Kernel.json.number text c = .ok (.Ok (s, e), c') ∧
      NumberSliceAt text (.Number s e) raw ∧
      raw ≠ [] ∧
      JsonNumberGrammar raw
  | .String s e esc =>
    ∃ chars : List Char, ScannedStringAt text (.String s e esc) chars
  | .Array first len =>
    first.val + len.val ≤ doc.links.val.length ∧
    ∀ p, p < len.val →
      ∃ eIdx : Std.U32,
        doc.links.val[first.val + p]? = some eIdx ∧
        eIdx.val < doc.items.val.length
  | .Object first len =>
    first.val + 2 * len.val ≤ doc.links.val.length ∧
    ∃ ks : List (List Char),
      ks.length = len.val ∧
      (ks.map String.ofList).Nodup ∧
      ∀ (p : Nat), p < len.val →
        ∃ (kIdx vIdx : Std.U32) (kItem : Kernel.json.Item) (kChars : List Char),
          ks[p]? = some kChars ∧
          doc.links.val[first.val + 2 * p]? = some kIdx ∧
          doc.links.val[first.val + 2 * p + 1]? = some vIdx ∧
          doc.items.val[kIdx.val]? = some kItem ∧
          ScannedStringAt text kItem kChars ∧
          vIdx.val < doc.items.val.length

/-- Whole-document well-formedness: every item in `doc.items` satisfies `ItemWF`. -/
def DocumentWF (text : Str) (doc : Kernel.json.Document) : Prop :=
  ∀ (i : Nat) (item : Kernel.json.Item),
    doc.items.val[i]? = some item → ItemWF text doc item

/-- Append-only extension relation on `doc.items` and `doc.links`. -/
def DocumentExtends (doc doc' : Kernel.json.Document) : Prop :=
  (∃ extI, doc'.items.val = doc.items.val ++ extI) ∧
  (∃ extL, doc'.links.val = doc.links.val ++ extL)

private theorem documentExtends_refl (doc : Kernel.json.Document) : DocumentExtends doc doc :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

private theorem documentExtends_trans {d1 d2 d3 : Kernel.json.Document}
    (h12 : DocumentExtends d1 d2) (h23 : DocumentExtends d2 d3) :
    DocumentExtends d1 d3 := by
  rcases h12 with ⟨⟨i1, hi1⟩, ⟨l1, hl1⟩⟩
  rcases h23 with ⟨⟨i2, hi2⟩, ⟨l2, hl2⟩⟩
  exact ⟨⟨i1 ++ i2, by rw [hi2, hi1, List.append_assoc]⟩,
    ⟨l1 ++ l2, by rw [hl2, hl1, List.append_assoc]⟩⟩

private theorem documentExtends_items_get {d1 d2 : Kernel.json.Document}
    (hext : DocumentExtends d1 d2) {i : Nat} {x : Kernel.json.Item}
    (h : d1.items.val[i]? = some x) :
    d2.items.val[i]? = some x := by
  rcases hext.1 with ⟨extI, hi⟩
  have hlt : i < d1.items.val.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [hi, List.getElem?_append_left hlt]; exact h

private theorem documentExtends_items_lt {d1 d2 : Kernel.json.Document}
    (hext : DocumentExtends d1 d2) {i : Nat} (h : i < d1.items.val.length) :
    i < d2.items.val.length := by
  rcases hext.1 with ⟨extI, hi⟩
  rw [hi, List.length_append]; omega

private theorem documentExtends_links_get {d1 d2 : Kernel.json.Document}
    (hext : DocumentExtends d1 d2) {i : Nat} {x : Std.U32}
    (h : d1.links.val[i]? = some x) :
    d2.links.val[i]? = some x := by
  rcases hext.2 with ⟨extL, hl⟩
  have hlt : i < d1.links.val.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [hl, List.getElem?_append_left hlt]; exact h

private theorem documentExtends_links_le {d1 d2 : Kernel.json.Document}
    (hext : DocumentExtends d1 d2) {n : Nat} (h : n ≤ d1.links.val.length) :
    n ≤ d2.links.val.length := by
  rcases hext.2 with ⟨extL, hl⟩
  rw [hl, List.length_append]; omega

/-- `ItemWF` is monotone under append-only extensions of `items` and `links`. -/
theorem itemWF_mono {text : Str} {d1 d2 : Kernel.json.Document}
    (hext : DocumentExtends d1 d2) {item : Kernel.json.Item}
    (hwf : ItemWF text d1 item) : ItemWF text d2 item := by
  cases item with
  | Null => trivial
  | Bool _ => trivial
  | Number s e => exact hwf
  | String s e esc => exact hwf
  | Array first len =>
    refine ⟨documentExtends_links_le hext hwf.1, fun p hp => ?_⟩
    obtain ⟨eIdx, hget, hlt⟩ := hwf.2 p hp
    exact ⟨eIdx, documentExtends_links_get hext hget, documentExtends_items_lt hext hlt⟩
  | Object first len =>
    obtain ⟨hlen, ks, hklen, hnodup, hmem⟩ := hwf
    refine ⟨documentExtends_links_le hext hlen, ks, hklen, hnodup, fun p hp => ?_⟩
    obtain ⟨kIdx, vIdx, kItem, kChars, hks, hk, hv, hki, hscan, hvlt⟩ := hmem p hp
    exact ⟨kIdx, vIdx, kItem, kChars, hks,
      documentExtends_links_get hext hk,
      documentExtends_links_get hext hv,
      documentExtends_items_get hext hki,
      hscan,
      documentExtends_items_lt hext hvlt⟩

private theorem documentWF_of_push {text : Str} {d1 d2 : Kernel.json.Document}
    {item : Kernel.json.Item}
    (hwf : DocumentWF text d1)
    (hi : d2.items.val = d1.items.val ++ [item])
    (hl : d2.links = d1.links)
    (hitem : ItemWF text d2 item) :
    DocumentWF text d2 := by
  have hext : DocumentExtends d1 d2 := ⟨⟨[item], hi⟩, ⟨[], by simp [hl]⟩⟩
  intro i it hget
  rw [hi] at hget
  by_cases hlt : i < d1.items.val.length
  · rw [List.getElem?_append_left hlt] at hget
    exact itemWF_mono hext (hwf i it hget)
  · rw [List.getElem?_append_right (by omega)] at hget
    have h0 : i - d1.items.val.length = 0 := by
      by_contra hne
      have hge : 1 ≤ i - d1.items.val.length := by omega
      rw [List.getElem?_eq_none (by simp; omega)] at hget
      cases hget
    rw [h0] at hget
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact hitem

private theorem documentWF_of_close {text : Str} {d1 d2 : Kernel.json.Document}
    {extL : List Std.U32}
    (hwf : DocumentWF text d1)
    (hi : d2.items = d1.items)
    (hl : d2.links.val = d1.links.val ++ extL) :
    DocumentWF text d2 := by
  have hext : DocumentExtends d1 d2 := ⟨⟨[], by simp [hi]⟩, ⟨extL, hl⟩⟩
  intro i it hget
  rw [hi] at hget
  exact itemWF_mono hext (hwf i it hget)

/-- Stack invariant during `Document.array_loop`: every entry in `doc.stack[base..]` is an
in-bounds item index in `doc.items`. -/
def ArrayStackWF (doc : Kernel.json.Document) (base : Nat) : Prop :=
  base ≤ doc.stack.val.length ∧
  ∀ x ∈ doc.stack.val.drop base, x.val < doc.items.val.length

private theorem arrayStackWF_push {d1 d2 : Kernel.json.Document} {base : Nat}
    {idx : Std.U32} {v : alloc.vec.Vec Std.U32}
    (h1 : ArrayStackWF d1 base)
    (hext : DocumentExtends d1 d2)
    (hstack : d2.stack.val = d1.stack.val)
    (hv : v.val = d2.stack.val ++ [idx])
    (hidx : idx.val < d2.items.val.length) :
    ArrayStackWF { d2 with stack := v } base := by
  have hbase := h1.1
  refine ⟨by rw [hv, hstack, List.length_append]; omega, ?_⟩
  intro x hx
  simp only at hx
  rw [hv, hstack, List.drop_append_of_le_length h1.1] at hx
  rcases List.mem_append.mp hx with hmem | hmem
  · exact documentExtends_items_lt hext (h1.2 x hmem)
  · simp at hmem; subst hmem; exact hidx

/-- Stack invariant during `Document.object_loop`: `doc.stack[base..]` holds an even-length
sequence of `(keyIdx, valIdx)` pairs where every `keyIdx` resolves to a `ScannedStringAt` item
and every `valIdx` is an in-bounds item index in `doc.items`. -/
def ObjectStackPairsWF (text : Str) (doc : Kernel.json.Document) (base : Nat) : Prop :=
  base ≤ doc.stack.val.length ∧
  ∃ ks : List (List Char),
    (doc.stack.val.drop base).length = 2 * ks.length ∧
    ∀ (p : Nat) (hp : p < ks.length),
      ∃ (kIdx vIdx : Std.U32) (kItem : Kernel.json.Item),
        (doc.stack.val.drop base)[2 * p]? = some kIdx ∧
        (doc.stack.val.drop base)[2 * p + 1]? = some vIdx ∧
        doc.items.val[kIdx.val]? = some kItem ∧
        ScannedStringAt text kItem (ks[p]'hp) ∧
        vIdx.val < doc.items.val.length

private theorem objectStackPairsWF_push_pair {text : Str}
    {d1 d2 : Kernel.json.Document} {base : Nat}
    {keyIdx valIdx : Std.U32} {keyItem : Kernel.json.Item} {keyChars : List Char}
    {v1 : alloc.vec.Vec Std.U32}
    (h1 : ObjectStackPairsWF text d1 base)
    (hext : DocumentExtends d1 d2)
    (hstack : d2.stack.val = d1.stack.val)
    (hv1 : v1.val = d2.stack.val ++ [keyIdx, valIdx])
    (hkey_get : d2.items.val[keyIdx.val]? = some keyItem)
    (hkey_scan : ScannedStringAt text keyItem keyChars)
    (hval_lt : valIdx.val < d2.items.val.length) :
    ObjectStackPairsWF text { d2 with stack := v1 } base := by
  obtain ⟨hbase, ks, hklen, hmem⟩ := h1
  refine ⟨by rw [hv1, hstack, List.length_append]; omega, ks ++ [keyChars], ?_, ?_⟩
  · simp only
    rw [hv1, hstack, List.drop_append_of_le_length hbase, List.length_append, List.length_append]
    simp [hklen]; omega
  · intro p hp
    simp only
    rw [hv1, hstack, List.drop_append_of_le_length hbase]
    by_cases hlt : p < ks.length
    · obtain ⟨kIdx, vIdx, kItem, hk, hv, hki, hscan, hvlt⟩ := hmem p hlt
      have h2p_lt : 2 * p < (d1.stack.val.drop base).length := by omega
      have h2p1_lt : 2 * p + 1 < (d1.stack.val.drop base).length := by omega
      refine ⟨kIdx, vIdx, kItem, ?_, ?_, documentExtends_items_get hext hki, ?_,
        documentExtends_items_lt hext hvlt⟩
      · rw [List.getElem?_append_left h2p_lt]; exact hk
      · rw [List.getElem?_append_left h2p1_lt]; exact hv
      · rw [List.getElem_append_left hlt]; exact hscan
    · have hpeq : p = ks.length := by simp at hp; omega
      subst hpeq
      have hge1 : (d1.stack.val.drop base).length ≤ 2 * ks.length := by omega
      have hge2 : (d1.stack.val.drop base).length ≤ 2 * ks.length + 1 := by omega
      refine ⟨keyIdx, valIdx, keyItem, ?_, ?_, hkey_get, ?_, hval_lt⟩
      · rw [List.getElem?_append_right hge1]
        have h0 : 2 * ks.length - (d1.stack.val.drop base).length = 0 := by omega
        rw [h0]; rfl
      · rw [List.getElem?_append_right hge2]
        have h1 : 2 * ks.length + 1 - (d1.stack.val.drop base).length = 1 := by omega
        rw [h1]; rfl
      · rw [List.getElem_append_right (Nat.le_refl _)]
        simp [hkey_scan]

/-- Build `ItemWF text doc (.Number s e)` directly from a successful `Kernel.json.number` call
on valid UTF-8 input. -/
private theorem json_number_ok_itemWF (w64 : System.Platform.numBits = 64)
    {text : Str} {textCs : List Char}
    (hutf8 : text.val = bytesOfChars textCs)
    (hlen : text.val.length < U32.max)
    {c c' : Std.Usize} (hc : c.val ≤ text.val.length)
    {s e : Std.U32}
    (hnum : Kernel.json.number text c = .ok (.Ok (s, e), c'))
    (doc : Kernel.json.Document) :
    c.val < c'.val ∧ c'.val ≤ text.val.length ∧ ItemWF text doc (.Number s e) := by
  obtain ⟨hs, he, hlt, hle, hne, p, hpv, hraw, _⟩ := json_number_ok_spec w64 hlen hc hnum
  let raw := (text.val.drop s.val).take (e.val - s.val)
  have hascii : ∀ b ∈ raw, b.val < 0x80 := by
    change ∀ b ∈ (text.val.drop s.val).take (e.val - s.val), b.val < 0x80
    rw [hraw]; exact p.bytes_ascii hpv
  have hraw_len : raw.length = e.val - s.val := by
    simp only [raw, List.length_take, List.length_drop]; omega
  have hcb_s : StdModel.charBoundary text s.val = true := by
    have hlt_s : s.val < text.val.length := by omega
    have hmem0 : text.val[s.val]'hlt_s ∈ raw := by
      have h0 : 0 < raw.length := by omega
      have := List.getElem_mem h0
      simpa [raw, List.getElem_take, List.getElem_drop] using this
    exact charBoundary_of_ascii_byte text s.val (List.getElem?_eq_getElem hlt_s) (hascii _ hmem0)
  have hcb_e : StdModel.charBoundary text e.val = true := by
    have hmem_last : text.val[e.val - 1]'(by omega) ∈ raw := by
      have hj : e.val - s.val - 1 < raw.length := by omega
      have h1 := List.getElem_mem hj
      simp only [raw, List.getElem_take, List.getElem_drop] at h1
      have hidx : s.val + (e.val - s.val - 1) = e.val - 1 := by omega
      simpa [hidx] using h1
    exact charBoundary_after_ascii_in_utf8 text textCs hutf8 e.val (by omega) (by omega)
      (hascii _ hmem_last)
  have hns : NumberSliceAt text (.Number s e) raw :=
    ⟨s, e, rfl, by omega, by omega, hcb_s, hcb_e, rfl⟩
  exact ⟨hlt, hle, c, c', raw, hs.symm, he.symm, hnum, hns, hne, ⟨p, hpv, hraw⟩⟩

/-! ## Section 3: Mutual Fixpoint Soundness of `Kernel.json.Document.value` -/

/-- Postcondition for a successful `Document.value` / `Document.array` / `Document.object` call. -/
def ValueOkPost (text : Str) (self : Kernel.json.Document) (cursor : Std.Usize)
    (idx : Std.U32) (self' : Kernel.json.Document) (cursor' : Std.Usize) : Prop :=
  cursor.val < cursor'.val ∧
  cursor'.val ≤ text.val.length ∧
  self'.items.val.length + cursor.val ≤ self.items.val.length + cursor'.val ∧
  (self'.links.val.length + self'.stack.val.length) + cursor.val + 1 ≤
    (self.links.val.length + self.stack.val.length) + cursor'.val ∧
  self'.stack.val = self.stack.val ∧
  DocumentExtends self self' ∧
  DocumentWF text self' ∧
  idx.val < self'.items.val.length

/-- Postcondition for a loop completion (`Sum.inr (d', cursor')`) of `array_loop` / `object_loop`. -/
private def LoopDonePost (text : Str) (d : Kernel.json.Document) (cursor base : Std.Usize)
    (d' : Kernel.json.Document) (cursor' : Std.Usize) : Prop :=
  cursor.val < cursor'.val ∧
  cursor'.val ≤ text.val.length ∧
  d'.items.val.length + cursor.val + 1 ≤ d.items.val.length + cursor'.val ∧
  (d'.links.val.length + d'.stack.val.length) + cursor.val + 1 ≤
    (d.links.val.length + d.stack.val.length) + cursor'.val ∧
  base.val ≤ d'.stack.val.length ∧
  d'.stack.val.take base.val = d.stack.val.take base.val ∧
  DocumentExtends d d' ∧
  DocumentWF text d'

private def ArrayLoopResPost (text : Str) (d : Kernel.json.Document)
    (cursor base : Std.Usize)
    (res : (core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.json.Document × Std.Usize) ⊕ (Kernel.json.Document × Std.Usize)) : Prop :=
  match res with
  | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
  | .inr (d', c') => LoopDonePost text d cursor base d' c' ∧ ArrayStackWF d' base.val

private def ObjectLoopResPost (text : Str) (d : Kernel.json.Document)
    (cursor base : Std.Usize)
    (res : (core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.json.Document × Std.Usize) ⊕ (Kernel.json.Document × Std.Usize)) : Prop :=
  match res with
  | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
  | .inr (d', c') => LoopDonePost text d cursor base d' c' ∧ ObjectStackPairsWF text d' base.val

/-- Step lemma for `Kernel.json.Document.array` given the induction hypothesis on `array_loop`
at strictly larger cursors (`cursor.val < c`). -/
private theorem document_array_step (w64 : System.Platform.numBits = 64)
    {text : Str} (hlen : text.val.length < U32.max)
    (self : Kernel.json.Document) (cursor depth : Std.Usize)
    (idx : Std.U32) (self' : Kernel.json.Document) (cursor' : Std.Usize)
    (ih_aloop : ∀ d c dep base o i res,
      cursor.val < c.val → c.val ≤ text.val.length →
      d.items.val.length < c.val →
      d.links.val.length + d.stack.val.length < c.val →
      DocumentWF text d → ArrayStackWF d base.val →
      Kernel.json.Document.array_loop text d c dep base o i = .ok res →
      match res with
      | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
      | .inr (d', c') => LoopDonePost text d c base d' c' ∧ ArrayStackWF d' base.val)
    (hcur : cursor.val < text.val.length)
    (hit : self.items.val.length ≤ cursor.val)
    (hls : self.links.val.length + self.stack.val.length ≤ cursor.val)
    (hwf : DocumentWF text self)
    (hok : Kernel.json.Document.array self text cursor depth = .ok (.Ok idx, self', cursor')) :
    ValueOkPost text self cursor idx self' cursor' := by
  have hlen32 : text.val.length < 2 ^ 32 := by have := u32_max_val; omega
  rw [Kernel.json.Document.array.eq_def (bytes := text)] at hok
  by_cases hdep : depth ≥ Kernel.json.MAX_DEPTH
  · rw [ite_eq_left hdep] at hok
    obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    cases Result.ok_injective hok
  · rw [ite_eq_right hdep] at hok
    dsimp only [lift] at hok
    rw [Std.bind_ok] at hok
    have hadd1 := usize_wrapping_add_one w64 cursor (by have := u32_max_val; omega)
    let c1 := Std.Usize.wrapping_add cursor 1#usize
    have hc1_val : c1.val = cursor.val + 1 := hadd1
    obtain ⟨c2, hws, hle12, hle2l, _, _⟩ :=
      json_skip_whitespace_spec w64 text hlen32 c1 (by omega)
    rw [hws, Std.bind_ok, str_get_usize_eq, Std.bind_ok, option_u8_eq_some', Std.bind_ok] at hok
    let base := alloc.vec.Vec.len self.stack
    have hbase_val : base.val = self.stack.val.length := rfl
    cases hb : (text.val[c2.val]? == some 93#u8) with
    | true =>
      rw [hb, ite_eq_left rfl, Std.bind_ok] at hok
      have h93 : text.val[c2.val]? = some 93#u8 := by simpa using hb
      have hc2_lt : c2.val < text.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h93; cases h93
      have hadd2 := usize_wrapping_add_one w64 c2 (by have := u32_max_val; omega)
      obtain ⟨⟨⟨first, len⟩, self1⟩, hclose, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨i1, self2⟩, hpush, hok⟩ := bind_eq_ok hok
      have heq := Result.ok_injective hok
      cases heq
      obtain ⟨hc_i, hc_l, hc_s, hfirst, hlen0⟩ :=
        json_document_close_ok_inv (by rw [hbase_val]) (by omega) hclose
      have hlen_zero : len.val = 0 := by rw [hlen0, hbase_val]; omega
      have hwf1 := documentWF_of_close hwf hc_i hc_l
      obtain ⟨hp_i, hp_l, hp_s, hidx2⟩ :=
        json_document_push_ok_inv w64 (by rw [hc_i]; omega) hpush
      have harr_wf : ItemWF text self' (.Array first len) :=
        ⟨by rw [hp_l, hc_l, List.length_append]; omega, fun p hp => by omega⟩
      have hwf2 := documentWF_of_push hwf1 hp_i hp_l harr_wf
      have hext : DocumentExtends self self' :=
        ⟨⟨[.Array first len], by rw [hp_i, hc_i]⟩,
         ⟨self.stack.val.drop base.val, by rw [hp_l, hc_l]⟩⟩
      refine ⟨by omega, by omega, ?_, ?_, ?_, hext, hwf2,
        by rw [hp_i, List.length_append]; simp [hidx2]⟩
      · rw [hp_i, hc_i, List.length_append]; simp only [List.length_singleton]; omega
      · rw [hp_l, hc_l, hp_s, hc_s, hbase_val, List.length_append, List.length_drop,
          List.length_take]; omega
      · rw [hp_s, hc_s, hbase_val, List.take_length]
    | false =>
      rw [hb, ite_eq_right Bool.false_ne_true] at hok
      obtain ⟨s_res, halo, hok⟩ := bind_eq_ok hok
      have hstack0 : ArrayStackWF self base.val :=
        ⟨by rw [hbase_val], fun x hx => by rw [hbase_val, List.drop_length] at hx; cases hx⟩
      cases s_res with
      | inl t =>
        dsimp only at hok
        have heq := Result.ok_injective hok
        subst heq
        have hno := ih_aloop self c2 depth base (some 93#u8) Kernel.json.MAX_DEPTH
          (.inl (.Ok idx, self', cursor')) (by omega) hle2l (by omega) (by omega) hwf hstack0 halo
        exact absurd rfl (hno idx)
      | inr p =>
        rcases p with ⟨d, c3⟩
        dsimp only at hok
        obtain ⟨⟨hlt_l, hle_l, hit_l, hls_l, hbase_d, htake_d, hext_d, hwf_d⟩, hstk_d⟩ :=
          ih_aloop self c2 depth base (some 93#u8) Kernel.json.MAX_DEPTH (.inr (d, c3))
            (by omega) hle2l (by omega) (by omega) hwf hstack0 halo
        obtain ⟨⟨⟨first, len⟩, self1⟩, hclose, hok⟩ := bind_eq_ok hok
        obtain ⟨⟨i1, self2⟩, hpush, hok⟩ := bind_eq_ok hok
        have heq := Result.ok_injective hok
        cases heq
        obtain ⟨hc_i, hc_l, hc_s, hfirst, hlen_d⟩ :=
          json_document_close_ok_inv hbase_d (by omega) hclose
        have hwf1 := documentWF_of_close hwf_d hc_i hc_l
        obtain ⟨hp_i, hp_l, hp_s, hidx2⟩ :=
          json_document_push_ok_inv w64 (by rw [hc_i]; omega) hpush
        have harr_wf : ItemWF text self' (.Array first len) := by
          refine ⟨by rw [hp_l, hc_l, List.length_append, List.length_drop]; omega, ?_⟩
          intro p hp
          have hp_lt : p < (d.stack.val.drop base.val).length := by rw [List.length_drop]; omega
          refine ⟨(d.stack.val.drop base.val)[p]'hp_lt, ?_, ?_⟩
          · rw [hp_l, hc_l, hfirst, List.getElem?_append_right (Nat.le_add_right _ _)]
            rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hp_lt]
          · rw [hp_i, hc_i, List.length_append]
            have := hstk_d.2 _ (List.getElem_mem hp_lt)
            omega
        have hwf2 := documentWF_of_push hwf1 hp_i hp_l harr_wf
        have hext12 : DocumentExtends d self' :=
          ⟨⟨[.Array first len], by rw [hp_i, hc_i]⟩,
           ⟨d.stack.val.drop base.val, by rw [hp_l, hc_l]⟩⟩
        refine ⟨by omega, hle_l, ?_, ?_, ?_, documentExtends_trans hext_d hext12, hwf2,
          by rw [hp_i, List.length_append]; simp [hidx2]⟩
        · rw [hp_i, hc_i, List.length_append]; simp only [List.length_singleton]; omega
        · rw [hp_l, hc_l, hp_s, hc_s, List.length_append, List.length_drop, List.length_take]; omega
        · rw [hp_s, hc_s, htake_d, hbase_val, List.take_length]

/-- Step lemma for `Kernel.json.Document.object` given the induction hypothesis on `object_loop`
at strictly larger cursors (`cursor.val < c`). -/
private theorem document_object_step (w64 : System.Platform.numBits = 64)
    {text : Str} {textCs : List Char}
    (hutf8 : text.val = bytesOfChars textCs)
    (hlen : text.val.length < U32.max)
    (self : Kernel.json.Document) (cursor depth : Std.Usize)
    (idx : Std.U32) (self' : Kernel.json.Document) (cursor' : Std.Usize)
    (ih_oloop : ∀ d c dep base o i res,
      cursor.val < c.val → c.val ≤ text.val.length →
      d.items.val.length < c.val →
      d.links.val.length + d.stack.val.length < c.val →
      DocumentWF text d → ObjectStackPairsWF text d base.val →
      Kernel.json.Document.object_loop text d c dep base o i = .ok res →
      match res with
      | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
      | .inr (d', c') => LoopDonePost text d c base d' c' ∧ ObjectStackPairsWF text d' base.val)
    (hcur : cursor.val < text.val.length)
    (hit : self.items.val.length ≤ cursor.val)
    (hls : self.links.val.length + self.stack.val.length ≤ cursor.val)
    (hwf : DocumentWF text self)
    (hok : Kernel.json.Document.object self text cursor depth = .ok (.Ok idx, self', cursor')) :
    ValueOkPost text self cursor idx self' cursor' := by
  have hlen32 : text.val.length < 2 ^ 32 := by have := u32_max_val; omega
  rw [Kernel.json.Document.object.eq_def (bytes := text)] at hok
  by_cases hdep : depth ≥ Kernel.json.MAX_DEPTH
  · rw [ite_eq_left hdep] at hok
    obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    cases Result.ok_injective hok
  · rw [ite_eq_right hdep] at hok
    dsimp only [lift] at hok
    rw [Std.bind_ok] at hok
    have hadd1 := usize_wrapping_add_one w64 cursor (by have := u32_max_val; omega)
    let c1 := Std.Usize.wrapping_add cursor 1#usize
    have hc1_val : c1.val = cursor.val + 1 := hadd1
    obtain ⟨c2, hws, hle12, hle2l, _, _⟩ :=
      json_skip_whitespace_spec w64 text hlen32 c1 (by omega)
    rw [hws, Std.bind_ok, str_get_usize_eq, Std.bind_ok, option_u8_eq_some', Std.bind_ok] at hok
    let base := alloc.vec.Vec.len self.stack
    have hbase_val : base.val = self.stack.val.length := rfl
    obtain ⟨s_sum, hs_sum, hok⟩ := bind_eq_ok hok
    cases s_sum with
    | inr t =>
      dsimp only at hok
      have heq := Result.ok_injective hok
      subst heq
      cases hb : (text.val[c2.val]? == some 125#u8) with
      | true =>
        rw [hb, ite_eq_left rfl, Std.bind_ok] at hs_sum
        cases Result.ok_injective hs_sum
      | false =>
        rw [hb, ite_eq_right Bool.false_ne_true] at hs_sum
        obtain ⟨s1, holo, hs_sum⟩ := bind_eq_ok hs_sum
        cases s1 with
        | inr p => cases Result.ok_injective hs_sum
        | inl t' =>
          have h1 := Sum.inr.inj (Result.ok_injective hs_sum)
          subst h1
          have hstack0 : ObjectStackPairsWF text self base.val :=
            ⟨by rw [hbase_val], [], by rw [hbase_val, List.drop_length]; rfl,
              fun _ hp => by cases hp⟩
          have hno := ih_oloop self c2 depth base (some 125#u8) Kernel.json.MAX_DEPTH
            (.inl (.Ok idx, self', cursor')) (by omega) hle2l (by omega) (by omega) hwf hstack0 holo
          exact absurd rfl (hno idx)
    | inl p =>
      rcases p with ⟨d, c3⟩
      dsimp only at hok
      have hd_spec :
          cursor.val + 1 < c3.val ∧
          c3.val ≤ text.val.length ∧
          d.items.val.length + cursor.val + 1 ≤ self.items.val.length + c3.val ∧
          (d.links.val.length + d.stack.val.length) + cursor.val + 1 ≤
            (self.links.val.length + self.stack.val.length) + c3.val ∧
          base.val ≤ d.stack.val.length ∧
          d.stack.val.take base.val = self.stack.val ∧
          DocumentExtends self d ∧
          DocumentWF text d ∧
          ObjectStackPairsWF text d base.val := by
        cases hb : (text.val[c2.val]? == some 125#u8) with
        | true =>
          rw [hb, ite_eq_left rfl, Std.bind_ok] at hs_sum
          have h125 : text.val[c2.val]? = some 125#u8 := by simpa using hb
          have hc2_lt : c2.val < text.val.length := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at h125; cases h125
          have hadd2 := usize_wrapping_add_one w64 c2 (by have := u32_max_val; omega)
          have hpair := Sum.inl.inj (Result.ok_injective hs_sum)
          cases hpair
          exact ⟨by omega, by omega, by omega, by omega, by rw [hbase_val],
            by rw [hbase_val, List.take_length], documentExtends_refl self, hwf,
            ⟨by rw [hbase_val], [], by rw [hbase_val, List.drop_length]; rfl,
              fun _ hp => by cases hp⟩⟩
        | false =>
          rw [hb, ite_eq_right Bool.false_ne_true] at hs_sum
          obtain ⟨s1, holo, hs_sum⟩ := bind_eq_ok hs_sum
          cases s1 with
          | inl _ => cases Result.ok_injective hs_sum
          | inr p' =>
            have hpair := Sum.inl.inj (Result.ok_injective hs_sum)
            subst hpair
            have hstack0 : ObjectStackPairsWF text self base.val :=
              ⟨by rw [hbase_val], [], by rw [hbase_val, List.drop_length]; rfl,
                fun _ hp => by cases hp⟩
            obtain ⟨⟨hlt_l, hle_l, hit_l, hls_l, hbase_d, htake_d, hext_d, hwf_d⟩, hstk_d⟩ :=
              ih_oloop self c2 depth base (some 125#u8) Kernel.json.MAX_DEPTH (.inr (d, c3))
                (by omega) hle2l (by omega) (by omega) hwf hstack0 holo
            rw [hbase_val, List.take_length] at htake_d
            exact ⟨by omega, hle_l, by omega, by omega, hbase_d, htake_d, hext_d, hwf_d, hstk_d⟩
      obtain ⟨hlt_d, hle_d, hit_d, hls_d, hbase_d, htake_d, hext_d, hwf_d, hstk_d⟩ := hd_spec
      obtain ⟨r_dup, hdup, hok⟩ := bind_eq_ok hok
      cases r_dup with
      | Err e => cases Result.ok_injective hok
      | Ok u =>
        cases u
        dsimp only at hok
        obtain ⟨⟨⟨first, len⟩, self1⟩, hclose, hok⟩ := bind_eq_ok hok
        obtain ⟨q, hdiv, hok⟩ := bind_eq_ok hok
        obtain ⟨⟨i1, self2⟩, hpush, hok⟩ := bind_eq_ok hok
        have heq := Result.ok_injective hok
        cases heq
        obtain ⟨_, ks, hklen, hmem⟩ := hstk_d
        have hnodup : (ks.map String.ofList).Nodup :=
          json_reject_duplicate_keys_nodup_of_ok w64 d text textCs base hutf8 hbase_d ks hklen
            (fun p hp => by
              obtain ⟨kIdx, _, kItem, hk, _, hki, hscan, _⟩ := hmem p hp
              exact ⟨kIdx, kItem, hk, hki, hscan⟩) hdup
        obtain ⟨hc_i, hc_l, hc_s, hfirst, hlen_d⟩ :=
          json_document_close_ok_inv hbase_d (by omega) hclose
        obtain ⟨q', hdiv', hq'_val⟩ := u32_div_two_eq len
        have hq_eq : q = q' := Result.ok_injective (hdiv.symm.trans hdiv')
        have hq_val : q.val = ks.length := by
          rw [hq_eq, hq'_val, hlen_d]
          have hdl : (d.stack.val.drop base.val).length = d.stack.val.length - base.val :=
            List.length_drop
          omega
        have hwf1 := documentWF_of_close hwf_d hc_i hc_l
        obtain ⟨hp_i, hp_l, hp_s, hidx2⟩ :=
          json_document_push_ok_inv w64 (by rw [hc_i]; omega) hpush
        have hext_d2 : DocumentExtends d self' :=
          ⟨⟨[.Object first q], by rw [hp_i, hc_i]⟩,
           ⟨d.stack.val.drop base.val, by rw [hp_l, hc_l]⟩⟩
        have hobj_wf : ItemWF text self' (.Object first q) := by
          refine ⟨by rw [hp_l, hc_l, List.length_append]; omega, ks, by omega, hnodup, ?_⟩
          intro p hp
          have hp_ks : p < ks.length := by omega
          obtain ⟨kIdx, vIdx, kItem, hk, hv, hki, hscan, hvlt⟩ := hmem p hp_ks
          refine ⟨kIdx, vIdx, kItem, ks[p]'hp_ks, List.getElem?_eq_getElem hp_ks,
            ?_, ?_, documentExtends_items_get hext_d2 hki, hscan,
            documentExtends_items_lt hext_d2 hvlt⟩
          · rw [hp_l, hc_l, hfirst, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            exact hk
          · rw [hp_l, hc_l, hfirst, List.getElem?_append_right (by omega)]
            have hsub : d.links.val.length + 2 * p + 1 - d.links.val.length = 2 * p + 1 := by omega
            rw [hsub]
            exact hv
        have hwf2 := documentWF_of_push hwf1 hp_i hp_l hobj_wf
        refine ⟨by omega, hle_d, ?_, ?_, ?_, documentExtends_trans hext_d hext_d2, hwf2,
          by rw [hp_i, List.length_append]; simp [hidx2]⟩
        · rw [hp_i, hc_i, List.length_append]; simp only [List.length_singleton]; omega
        · rw [hp_l, hc_l, hp_s, hc_s, List.length_append, List.length_drop, List.length_take]; omega
        · rw [hp_s, hc_s, htake_d]

/-- Step lemma for `Kernel.json.Document.value` given `array` and `object` at cursors `≥ cursor`. -/
private theorem document_value_step (w64 : System.Platform.numBits = 64)
    {text : Str} {textCs : List Char}
    (hutf8 : text.val = bytesOfChars textCs)
    (hlen : text.val.length < U32.max)
    (self : Kernel.json.Document) (cursor depth : Std.Usize)
    (idx : Std.U32) (self' : Kernel.json.Document) (cursor' : Std.Usize)
    (ih_arr : ∀ d c dep idx1 d1 c1,
      cursor.val ≤ c.val → c.val < text.val.length →
      d.items.val.length ≤ c.val → d.links.val.length + d.stack.val.length ≤ c.val →
      DocumentWF text d →
      Kernel.json.Document.array d text c dep = .ok (.Ok idx1, d1, c1) →
      ValueOkPost text d c idx1 d1 c1)
    (ih_obj : ∀ d c dep idx1 d1 c1,
      cursor.val ≤ c.val → c.val < text.val.length →
      d.items.val.length ≤ c.val → d.links.val.length + d.stack.val.length ≤ c.val →
      DocumentWF text d →
      Kernel.json.Document.object d text c dep = .ok (.Ok idx1, d1, c1) →
      ValueOkPost text d c idx1 d1 c1)
    (hcur : cursor.val ≤ text.val.length)
    (hit : self.items.val.length ≤ cursor.val)
    (hls : self.links.val.length + self.stack.val.length ≤ cursor.val)
    (hwf : DocumentWF text self)
    (hok : Kernel.json.Document.value self text cursor depth = .ok (.Ok idx, self', cursor')) :
    ValueOkPost text self cursor idx self' cursor' := by
  have hlen32 : text.val.length < 2 ^ 32 := by have := u32_max_val; omega
  rw [Kernel.json.Document.value.eq_def (bytes := text)] at hok
  obtain ⟨c1, hws, hle_c1, hle_c1l, _, _⟩ :=
    json_skip_whitespace_spec w64 text hlen32 cursor hcur
  rw [hws, Std.bind_ok, str_get_usize_eq, Std.bind_ok] at hok
  cases ho : text.val[c1.val]? with
  | none =>
    rw [ho] at hok
    obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    cases Result.ok_injective hok
  | some b =>
    rw [ho] at hok
    have hc1_lt : c1.val < text.val.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at ho; cases ho
    obtain ⟨s_sum, hs_sum, hmatch⟩ := bind_eq_ok hok
    cases s_sum with
    | inl _ =>
      obtain ⟨⟨r, c2⟩, hnum, hmatch⟩ := bind_eq_ok hmatch
      cases r with
      | Err e => cases Result.ok_injective hmatch
      | Ok se =>
        rcases se with ⟨s, e⟩
        obtain ⟨⟨i1, self1⟩, hpush, hmatch⟩ := bind_eq_ok hmatch
        have heq := Result.ok_injective hmatch
        cases heq
        obtain ⟨hlt_n, hle_n, hitem_wf⟩ :=
          json_number_ok_itemWF w64 hutf8 hlen hle_c1l hnum self'
        obtain ⟨hi1, hl1, hst1, hidx1⟩ :=
          json_document_push_ok_inv w64 (by omega) hpush
        have hwf' := documentWF_of_push hwf hi1 hl1 hitem_wf
        refine ⟨by omega, hle_n, ?_, ?_, congrArg alloc.vec.Vec.val hst1,
          ⟨⟨[.Number s e], hi1⟩, ⟨[], by simp [hl1]⟩⟩,
          hwf', by rw [hi1, List.length_append]; simp [hidx1]⟩
        · rw [hi1, List.length_append]; simp; omega
        · rw [hl1, hst1]; omega
    | inr t =>
      have ht := Result.ok_injective hmatch
      subst ht
      split at hs_sum
      · -- 123 ('{'): object
        obtain ⟨⟨r, self1, c2⟩, hobj, hs_sum⟩ := bind_eq_ok hs_sum
        have h1 := Sum.inr.inj (Result.ok_injective hs_sum)
        cases h1
        obtain ⟨hlt_o, hle_o, hit_o, hls_o, hst_o, hext_o, hwf_o, hidx_o⟩ :=
          ih_obj self c1 depth idx self' cursor' hle_c1 hc1_lt (by omega) (by omega) hwf hobj
        exact ⟨by omega, hle_o, by omega, by omega, hst_o, hext_o, hwf_o, hidx_o⟩
      · -- 91 ('['): array
        obtain ⟨⟨r, self1, c2⟩, harr, hs_sum⟩ := bind_eq_ok hs_sum
        have h1 := Sum.inr.inj (Result.ok_injective hs_sum)
        cases h1
        obtain ⟨hlt_a, hle_a, hit_a, hls_a, hst_a, hext_a, hwf_a, hidx_a⟩ :=
          ih_arr self c1 depth idx self' cursor' hle_c1 hc1_lt (by omega) (by omega) hwf harr
        exact ⟨by omega, hle_a, by omega, by omega, hst_a, hext_a, hwf_a, hidx_a⟩
      · -- 34 ('"'): string
        obtain ⟨⟨r, c2⟩, hstr, hs_sum⟩ := bind_eq_ok hs_sum
        cases r with
        | Err e =>
          have h1 := Sum.inr.inj (Result.ok_injective hs_sum); cases h1
        | Ok val =>
          rcases val with ⟨s, e, esc⟩
          obtain ⟨⟨i1, self1⟩, hpush, hs_sum⟩ := bind_eq_ok hs_sum
          have h1 := Sum.inr.inj (Result.ok_injective hs_sum)
          cases h1
          obtain ⟨hc2_ge, hc2_le, out, hscan⟩ :=
            json_string_ok_scannedStringAt hutf8 hlen ho hstr
          obtain ⟨hi1, hl1, hst1, hidx1⟩ :=
            json_document_push_ok_inv w64 (by omega) hpush
          have hwf' := documentWF_of_push hwf hi1 hl1 ⟨out, hscan⟩
          refine ⟨by omega, hc2_le, ?_, ?_, congrArg alloc.vec.Vec.val hst1,
            ⟨⟨[.String s e esc], hi1⟩, ⟨[], by simp [hl1]⟩⟩,
            hwf', by rw [hi1, List.length_append]; simp [hidx1]⟩
          · rw [hi1, List.length_append]; simp; omega
          · rw [hl1, hst1]; omega
      · -- 116 ('t'): literal "true"
        dsimp only [lift] at hs_sum
        rw [Std.bind_ok] at hs_sum
        obtain ⟨⟨r, self1, c2⟩, hlit, hs_sum⟩ := bind_eq_ok hs_sum
        have h1 := Sum.inr.inj (Result.ok_injective hs_sum)
        cases h1
        obtain ⟨hc2_eq, hc2_le, hi1, hl1, hst1, hidx1⟩ :=
          json_document_literal_ok_inv w64 hlen hle_c1l (by omega) hlit
        have hw4 : (Array.to_slice (Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8])).val.length = 4 := by
          decide
        rw [hw4] at hc2_eq
        have hwf' := documentWF_of_push hwf hi1 hl1 trivial
        refine ⟨by omega, hc2_le, ?_, ?_, congrArg alloc.vec.Vec.val hst1,
          ⟨⟨[.Bool true], hi1⟩, ⟨[], by simp [hl1]⟩⟩,
          hwf', by rw [hi1, List.length_append]; simp [hidx1]⟩
        · rw [hi1, List.length_append]; simp; omega
        · rw [hl1, hst1]; omega
      · -- 102 ('f'): literal "false"
        dsimp only [lift] at hs_sum
        rw [Std.bind_ok] at hs_sum
        obtain ⟨⟨r, self1, c2⟩, hlit, hs_sum⟩ := bind_eq_ok hs_sum
        have h1 := Sum.inr.inj (Result.ok_injective hs_sum)
        cases h1
        obtain ⟨hc2_eq, hc2_le, hi1, hl1, hst1, hidx1⟩ :=
          json_document_literal_ok_inv w64 hlen hle_c1l (by omega) hlit
        have hw5 : (Array.to_slice (Array.make 5#usize [102#u8, 97#u8, 108#u8, 115#u8, 101#u8])).val.length = 5 := by
          decide
        rw [hw5] at hc2_eq
        have hwf' := documentWF_of_push hwf hi1 hl1 trivial
        refine ⟨by omega, hc2_le, ?_, ?_, congrArg alloc.vec.Vec.val hst1,
          ⟨⟨[.Bool false], hi1⟩, ⟨[], by simp [hl1]⟩⟩,
          hwf', by rw [hi1, List.length_append]; simp [hidx1]⟩
        · rw [hi1, List.length_append]; simp; omega
        · rw [hl1, hst1]; omega
      · -- 110 ('n'): literal "null"
        dsimp only [lift] at hs_sum
        rw [Std.bind_ok] at hs_sum
        obtain ⟨⟨r, self1, c2⟩, hlit, hs_sum⟩ := bind_eq_ok hs_sum
        have h1 := Sum.inr.inj (Result.ok_injective hs_sum)
        cases h1
        obtain ⟨hc2_eq, hc2_le, hi1, hl1, hst1, hidx1⟩ :=
          json_document_literal_ok_inv w64 hlen hle_c1l (by omega) hlit
        have hw4 : (Array.to_slice (Array.make 4#usize [110#u8, 117#u8, 108#u8, 108#u8])).val.length = 4 := by
          decide
        rw [hw4] at hc2_eq
        have hwf' := documentWF_of_push hwf hi1 hl1 trivial
        refine ⟨by omega, hc2_le, ?_, ?_, congrArg alloc.vec.Vec.val hst1,
          ⟨⟨[.Null], hi1⟩, ⟨[], by simp [hl1]⟩⟩,
          hwf', by rw [hi1, List.length_append]; simp [hidx1]⟩
        · rw [hi1, List.length_append]; simp; omega
        · rw [hl1, hst1]; omega
      · -- 45 ('-'): returned Sum.inl, impossible
        cases Result.ok_injective hs_sum
      · -- default: either Sum.inl (digit) or Err
        split at hs_sum
        · split at hs_sum
          · cases Result.ok_injective hs_sum
          · obtain ⟨_, _, hs_sum⟩ := bind_eq_ok hs_sum
            have h1 := Sum.inr.inj (Result.ok_injective hs_sum); cases h1
        · obtain ⟨_, _, hs_sum⟩ := bind_eq_ok hs_sum
          have h1 := Sum.inr.inj (Result.ok_injective hs_sum); cases h1

/-- Step lemma for `Kernel.json.Document.array_loop` given `value` at `cursor` and `array_loop`
at strictly larger cursors (`cursor.val < c`). -/
private theorem document_array_loop_step (w64 : System.Platform.numBits = 64)
    {text : Str} (hlen : text.val.length < U32.max)
    (d : Kernel.json.Document) (cursor depth base : Std.Usize)
    (o : Option Std.U8) (i : Std.Usize)
    (res : (core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.json.Document × Std.Usize) ⊕ (Kernel.json.Document × Std.Usize))
    (ih_val : ∀ self dep idx1 self1 c1,
      self.items.val.length ≤ cursor.val →
      self.links.val.length + self.stack.val.length ≤ cursor.val →
      DocumentWF text self →
      Kernel.json.Document.value self text cursor dep = .ok (.Ok idx1, self1, c1) →
      ValueOkPost text self cursor idx1 self1 c1)
    (ih_aloop : ∀ d1 c1 dep base1 o1 i1 res1,
      cursor.val < c1.val → c1.val ≤ text.val.length →
      d1.items.val.length < c1.val →
      d1.links.val.length + d1.stack.val.length < c1.val →
      DocumentWF text d1 → ArrayStackWF d1 base1.val →
      Kernel.json.Document.array_loop text d1 c1 dep base1 o1 i1 = .ok res1 →
      match res1 with
      | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
      | .inr (d', c') => LoopDonePost text d1 c1 base1 d' c' ∧ ArrayStackWF d' base1.val)
    (_hcur : cursor.val ≤ text.val.length)
    (hit : d.items.val.length < cursor.val)
    (hls : d.links.val.length + d.stack.val.length < cursor.val)
    (hwf : DocumentWF text d) (hstk : ArrayStackWF d base.val)
    (hok : Kernel.json.Document.array_loop text d cursor depth base o i = .ok res) :
    ArrayLoopResPost text d cursor base res := by
  have hlen32 : text.val.length < 2 ^ 32 := by have := u32_max_val; omega
  have hbase_le : base.val ≤ d.stack.val.length := hstk.1
  rw [Kernel.json.Document.array_loop.eq_def (bytes := text)] at hok
  dsimp only [lift] at hok
  rw [Std.bind_ok] at hok
  obtain ⟨⟨r, self, c1⟩, hval, hok⟩ := bind_eq_ok hok
  obtain ⟨s_mid, hs_mid, hok⟩ := bind_eq_ok hok
  cases r with
  | Err e =>
    dsimp only at hs_mid
    have hs_eq := Result.ok_injective hs_mid
    subst hs_eq
    dsimp only at hok
    have hres := Result.ok_injective hok
    subst hres
    intro idx hcontr; cases hcontr
  | Ok val =>
    dsimp only at hs_mid
    obtain ⟨v, hv_push, hs_mid⟩ := bind_eq_ok hs_mid
    have hv_val := vec_push_ok_spec hv_push
    have hv_len : v.val.length = self.stack.val.length + 1 := by
      rw [hv_val, List.length_append]; rfl
    obtain ⟨hlt_v, hle_v, hit_v, hls_v, hst_v, hext_v, hwf_v, hidx_v⟩ :=
      ih_val d (Std.Usize.wrapping_add depth 1#usize) val self c1
        (by omega) (by omega) hwf hval
    obtain ⟨c2, hws, hle12, hle2l, _, _⟩ :=
      json_skip_whitespace_spec w64 text hlen32 c1 hle_v
    rw [hws, Std.bind_ok, str_get_usize_eq, Std.bind_ok] at hs_mid
    obtain ⟨s1, hs1, hs_mid⟩ := bind_eq_ok hs_mid
    cases s1 with
    | inl _ =>
      dsimp only at hs_mid
      obtain ⟨e, _, hs_mid⟩ := bind_eq_ok hs_mid
      have hs_eq := Result.ok_injective hs_mid
      subst hs_eq
      dsimp only at hok
      have hres := Result.ok_injective hok
      subst hres
      intro idx hcontr; cases hcontr
    | inr s2 =>
      dsimp only at hs_mid
      have hs_eq := Result.ok_injective hs_mid
      subst hs_eq
      cases ho1 : text.val[c2.val]? with
      | none =>
        rw [ho1] at hs1; cases Result.ok_injective hs1
      | some b =>
        rw [ho1] at hs1
        have hc2_lt : c2.val < text.val.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at ho1; cases ho1
        have hadd2 := usize_wrapping_add_one w64 c2 (by have := u32_max_val; omega)
        have hstk_v : ArrayStackWF { self with stack := v } base.val :=
          arrayStackWF_push hstk hext_v hst_v hv_val hidx_v
        have htake_v : v.val.take base.val = d.stack.val.take base.val := by
          rw [hv_val, hst_v, List.take_append_of_le_length hbase_le]
        dsimp only at hs1
        split at hs1
        · -- 93 (']'): loop finishes
          rw [Std.bind_ok] at hs1
          have hs2_eq := Sum.inr.inj (Result.ok_injective hs1)
          subst hs2_eq
          dsimp only at hok
          have hres := Result.ok_injective hok
          subst hres
          refine ⟨⟨by omega, by omega, by dsimp only; omega, ?_, ?_, htake_v, hext_v, hwf_v⟩, hstk_v⟩
          · dsimp only; rw [hv_len]; omega
          · rw [hv_len, hst_v]; omega
        · -- 44 (','): recursive array_loop
          rw [Std.bind_ok] at hs1
          have hs2_eq := Sum.inr.inj (Result.ok_injective hs1)
          subst hs2_eq
          dsimp only at hok
          let c3 := Std.Usize.wrapping_add c2 1#usize
          have hc3_val : c3.val = c2.val + 1 := hadd2
          have hih := ih_aloop { self with stack := v } c3 depth base o i res
            (by omega) (by omega) (by dsimp only; omega) (by dsimp only; rw [hv_len]; omega)
            hwf_v hstk_v hok
          cases res with
          | inl t => exact hih
          | inr p =>
            rcases p with ⟨d', cursor'⟩
            obtain ⟨⟨hlt_r, hle_r, hit_r, hls_r, hbase_r, htake_r, hext_r, hwf_r⟩, hstk_r⟩ := hih
            refine ⟨⟨by omega, hle_r, by dsimp only at hit_r; omega, ?_, hbase_r, ?_,
              documentExtends_trans hext_v hext_r, hwf_r⟩, hstk_r⟩
            · dsimp only at hls_r; rw [hv_len] at hls_r; omega
            · rw [htake_r, htake_v]
        · -- other byte: Sum.inl, impossible
          cases Result.ok_injective hs1

/-- Step lemma for `Kernel.json.Document.object_loop` given `value` and `object_loop` at strictly
larger cursors (`cursor.val < c`). -/
private theorem document_object_loop_step (w64 : System.Platform.numBits = 64)
    {text : Str} {textCs : List Char}
    (hutf8 : text.val = bytesOfChars textCs)
    (hlen : text.val.length < U32.max)
    (d : Kernel.json.Document) (cursor depth base : Std.Usize)
    (o : Option Std.U8) (i : Std.Usize)
    (res : (core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.json.Document × Std.Usize) ⊕ (Kernel.json.Document × Std.Usize))
    (ih_val : ∀ self c dep idx1 self1 c1,
      cursor.val < c.val → c.val ≤ text.val.length →
      self.items.val.length ≤ c.val →
      self.links.val.length + self.stack.val.length ≤ c.val →
      DocumentWF text self →
      Kernel.json.Document.value self text c dep = .ok (.Ok idx1, self1, c1) →
      ValueOkPost text self c idx1 self1 c1)
    (ih_oloop : ∀ d1 c1 dep base1 o1 i1 res1,
      cursor.val < c1.val → c1.val ≤ text.val.length →
      d1.items.val.length < c1.val →
      d1.links.val.length + d1.stack.val.length < c1.val →
      DocumentWF text d1 → ObjectStackPairsWF text d1 base1.val →
      Kernel.json.Document.object_loop text d1 c1 dep base1 o1 i1 = .ok res1 →
      match res1 with
      | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
      | .inr (d', c') => LoopDonePost text d1 c1 base1 d' c' ∧ ObjectStackPairsWF text d' base1.val)
    (hcur : cursor.val ≤ text.val.length)
    (hit : d.items.val.length < cursor.val)
    (hls : d.links.val.length + d.stack.val.length < cursor.val)
    (hwf : DocumentWF text d) (hstk : ObjectStackPairsWF text d base.val)
    (hok : Kernel.json.Document.object_loop text d cursor depth base o i = .ok res) :
    ObjectLoopResPost text d cursor base res := by
  have hlen32 : text.val.length < 2 ^ 32 := by have := u32_max_val; omega
  have hbase_le : base.val ≤ d.stack.val.length := hstk.1
  rw [Kernel.json.Document.object_loop.eq_def (bytes := text)] at hok
  obtain ⟨c1, hws1, hle_c1, hle_c1l, _, _⟩ :=
    json_skip_whitespace_spec w64 text hlen32 cursor hcur
  rw [hws1, Std.bind_ok, str_get_usize_eq, Std.bind_ok, option_u8_ne_some, Std.bind_ok] at hok
  obtain ⟨s_mid, hs_mid, hok⟩ := bind_eq_ok hok
  cases hne34 : (!(text.val[c1.val]? == some 34#u8)) with
  | true =>
    rw [hne34, ite_eq_left rfl] at hs_mid
    obtain ⟨e, _, hs_mid⟩ := bind_eq_ok hs_mid
    have hs_eq := Result.ok_injective hs_mid
    subst hs_eq
    dsimp only at hok
    have hres := Result.ok_injective hok
    subst hres
    intro idx hcontr; cases hcontr
  | false =>
    rw [hne34, ite_eq_right Bool.false_ne_true] at hs_mid
    have h34 : text.val[c1.val]? = some 34#u8 := by
      have : (text.val[c1.val]? == some 34#u8) = true := by
        cases h : (text.val[c1.val]? == some 34#u8) <;> simp [h] at hne34 ⊢
      simpa using this
    obtain ⟨⟨r_key, c2⟩, hstr, hs_mid⟩ := bind_eq_ok hs_mid
    cases r_key with
    | Err e =>
      have hs_eq := Result.ok_injective hs_mid
      subst hs_eq
      dsimp only at hok
      have hres := Result.ok_injective hok
      subst hres
      intro idx hcontr; cases hcontr
    | Ok val_key =>
      rcases val_key with ⟨ks, ke, kesc⟩
      obtain ⟨⟨keyIdx, self0⟩, hpush_k, hs_mid⟩ := bind_eq_ok hs_mid
      obtain ⟨hc2_ge, hc2_le, keyChars, hkey_scan⟩ :=
        json_string_ok_scannedStringAt hutf8 hlen h34 hstr
      obtain ⟨hpk_i, hpk_l, hpk_s, hkey_idx⟩ :=
        json_document_push_ok_inv w64 (by omega) hpush_k
      have hwf0 := documentWF_of_push hwf hpk_i hpk_l ⟨keyChars, hkey_scan⟩
      have hext0 : DocumentExtends d self0 :=
        ⟨⟨[.String ks ke kesc], hpk_i⟩, ⟨[], by simp [hpk_l]⟩⟩
      obtain ⟨c3, hws2, hle23, hle3l, _, _⟩ :=
        json_skip_whitespace_spec w64 text hlen32 c2 hc2_le
      obtain ⟨c3', hws2', hs_mid⟩ := bind_eq_ok hs_mid
      have hc3_eq : c3' = c3 := Result.ok_injective (hws2'.symm.trans hws2)
      rw [hc3_eq] at hs_mid
      rw [str_get_usize_eq, Std.bind_ok, option_u8_ne_some, Std.bind_ok] at hs_mid
      cases hne58 : (!(text.val[c3.val]? == some 58#u8)) with
      | true =>
        rw [hne58, ite_eq_left rfl] at hs_mid
        obtain ⟨e, _, hs_mid⟩ := bind_eq_ok hs_mid
        have hs_eq := Result.ok_injective hs_mid
        subst hs_eq
        dsimp only at hok
        have hres := Result.ok_injective hok
        subst hres
        intro idx hcontr; cases hcontr
      | false =>
        rw [hne58, ite_eq_right Bool.false_ne_true] at hs_mid
        have h58 : text.val[c3.val]? = some 58#u8 := by
          have : (text.val[c3.val]? == some 58#u8) = true := by
            cases h : (text.val[c3.val]? == some 58#u8) <;> simp [h] at hne58 ⊢
          simpa using this
        have hc3_lt : c3.val < text.val.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at h58; cases h58
        have hadd3 := usize_wrapping_add_one w64 c3 (by have := u32_max_val; omega)
        dsimp only [lift] at hs_mid
        rw [Std.bind_ok, Std.bind_ok] at hs_mid
        let c4 := Std.Usize.wrapping_add c3 1#usize
        have hc4_val : c4.val = c3.val + 1 := hadd3
        obtain ⟨⟨r1, self1, c5⟩, hval, hs_mid⟩ := bind_eq_ok hs_mid
        obtain ⟨s1, hs1, hs_mid⟩ := bind_eq_ok hs_mid
        have hs_eq : s_mid = s1 := by
          cases s1 <;> exact (Result.ok_injective hs_mid).symm
        subst hs_eq
        cases r1 with
        | Err e =>
          dsimp only at hs1
          have h1 := Result.ok_injective hs1
          subst h1
          dsimp only at hok
          have hres := Result.ok_injective hok
          subst hres
          intro idx hcontr; cases hcontr
        | Ok val1 =>
          dsimp only at hs1
          obtain ⟨hlt_v, hle_v, hit_v, hls_v, hst_v, hext_v, hwf_v, hidx_v⟩ :=
            ih_val self0 c4 (Std.Usize.wrapping_add depth 1#usize) val1 self1 c5
              (by omega) (by omega) (by rw [hpk_i, List.length_append]; simp; omega)
              (by rw [hpk_l, hpk_s]; omega) hwf0 hval
          obtain ⟨v, hv_push, hs1⟩ := bind_eq_ok hs1
          obtain ⟨v1, hv1_push, hs1⟩ := bind_eq_ok hs1
          have hv_val := vec_push_ok_spec hv_push
          have hv1_val : v1.val = self1.stack.val ++ [keyIdx, val1] := by
            rw [vec_push_ok_spec hv1_push, hv_val, List.append_assoc]; rfl
          have hv1_len : v1.val.length = self1.stack.val.length + 2 := by
            rw [hv1_val, List.length_append]; rfl
          obtain ⟨c6, hws3, hle56, hle6l, _, _⟩ :=
            json_skip_whitespace_spec w64 text hlen32 c5 hle_v
          rw [hws3, Std.bind_ok, str_get_usize_eq, Std.bind_ok] at hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ =>
            dsimp only at hs1
            obtain ⟨e, _, hs1⟩ := bind_eq_ok hs1
            have h1 := Result.ok_injective hs1
            subst h1
            dsimp only at hok
            have hres := Result.ok_injective hok
            subst hres
            intro idx hcontr; cases hcontr
          | inr s3 =>
            dsimp only at hs1
            have h1 := Result.ok_injective hs1
            subst h1
            cases ho3 : text.val[c6.val]? with
            | none =>
              rw [ho3] at hs2; cases Result.ok_injective hs2
            | some b =>
              rw [ho3] at hs2
              have hc6_lt : c6.val < text.val.length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at ho3; cases ho3
              have hadd6 := usize_wrapping_add_one w64 c6 (by have := u32_max_val; omega)
              have hext_01 : DocumentExtends d self1 := documentExtends_trans hext0 hext_v
              have hkey_get0 : self0.items.val[keyIdx.val]? = some (.String ks ke kesc) := by
                rw [hpk_i, hkey_idx, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self]; rfl
              have hkey_get1 : self1.items.val[keyIdx.val]? = some (.String ks ke kesc) :=
                documentExtends_items_get hext_v hkey_get0
              have hst_01 : self1.stack.val = d.stack.val := by rw [hst_v, hpk_s]
              have hstk1 : ObjectStackPairsWF text { self1 with stack := v1 } base.val :=
                objectStackPairsWF_push_pair hstk hext_01 hst_01 hv1_val hkey_get1 hkey_scan hidx_v
              have htake1 : v1.val.take base.val = d.stack.val.take base.val := by
                rw [hv1_val, hst_01, List.take_append_of_le_length hbase_le]
              have hit_d1 : self1.items.val.length + cursor.val + 2 ≤ d.items.val.length + c5.val := by
                rw [hpk_i, List.length_append] at hit_v; simp at hit_v; omega
              have hls_d1 : (self1.links.val.length + v1.val.length) + cursor.val + 1 ≤
                  (d.links.val.length + d.stack.val.length) + c5.val := by
                rw [hpk_l, hpk_s] at hls_v
                rw [hv1_len]; omega
              dsimp only at hs2
              split at hs2
              · -- 125 ('}'): loop finishes
                rw [Std.bind_ok] at hs2
                have hs3_eq := Sum.inr.inj (Result.ok_injective hs2)
                subst hs3_eq
                dsimp only at hok
                have hres := Result.ok_injective hok
                subst hres
                refine ⟨⟨by omega, by omega, by dsimp only; omega, by dsimp only; omega, ?_,
                  htake1, hext_01, hwf_v⟩, hstk1⟩
                rw [hv1_len, hst_01]; omega
              · -- 44 (','): recursive object_loop
                rw [Std.bind_ok] at hs2
                have hs3_eq := Sum.inr.inj (Result.ok_injective hs2)
                subst hs3_eq
                dsimp only at hok
                let c7 := Std.Usize.wrapping_add c6 1#usize
                have hc7_val : c7.val = c6.val + 1 := hadd6
                have hih := ih_oloop { self1 with stack := v1 } c7 depth base o i res
                  (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega) hwf_v hstk1 hok
                cases res with
                | inl t => exact hih
                | inr p =>
                  rcases p with ⟨d', cursor'⟩
                  obtain ⟨⟨hlt_r, hle_r, hit_r, hls_r, hbase_r, htake_r, hext_r, hwf_r⟩, hstk_r⟩ := hih
                  dsimp only at hit_r hls_r
                  refine ⟨⟨by omega, hle_r, by omega, by omega, hbase_r, ?_,
                    documentExtends_trans hext_01 hext_r, hwf_r⟩, hstk_r⟩
                  rw [htake_r, htake1]
              · -- other byte: Sum.inl, impossible
                cases Result.ok_injective hs2

/-- Combined strong-induction invariant over remaining bytes `rem = text.val.length - cursor.val`
for the five mutually recursive parser functions `array`, `object`, `value`, `array_loop`, and
`object_loop`. -/
private theorem document_mutual_wf_by_rem (w64 : System.Platform.numBits = 64)
    {text : Str} {textCs : List Char}
    (hutf8 : text.val = bytesOfChars textCs)
    (hlen : text.val.length < U32.max) :
    ∀ rem : Nat,
      (∀ self cursor depth idx self' cursor',
        text.val.length - cursor.val = rem →
        cursor.val < text.val.length →
        self.items.val.length ≤ cursor.val →
        self.links.val.length + self.stack.val.length ≤ cursor.val →
        DocumentWF text self →
        Kernel.json.Document.array self text cursor depth = .ok (.Ok idx, self', cursor') →
        ValueOkPost text self cursor idx self' cursor') ∧
      (∀ self cursor depth idx self' cursor',
        text.val.length - cursor.val = rem →
        cursor.val < text.val.length →
        self.items.val.length ≤ cursor.val →
        self.links.val.length + self.stack.val.length ≤ cursor.val →
        DocumentWF text self →
        Kernel.json.Document.object self text cursor depth = .ok (.Ok idx, self', cursor') →
        ValueOkPost text self cursor idx self' cursor') ∧
      (∀ self cursor depth idx self' cursor',
        text.val.length - cursor.val = rem →
        cursor.val ≤ text.val.length →
        self.items.val.length ≤ cursor.val →
        self.links.val.length + self.stack.val.length ≤ cursor.val →
        DocumentWF text self →
        Kernel.json.Document.value self text cursor depth = .ok (.Ok idx, self', cursor') →
        ValueOkPost text self cursor idx self' cursor') ∧
      (∀ d cursor depth base o i res,
        text.val.length - cursor.val = rem →
        cursor.val ≤ text.val.length →
        d.items.val.length < cursor.val →
        d.links.val.length + d.stack.val.length < cursor.val →
        DocumentWF text d → ArrayStackWF d base.val →
        Kernel.json.Document.array_loop text d cursor depth base o i = .ok res →
        match res with
        | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
        | .inr (d', c') => LoopDonePost text d cursor base d' c' ∧ ArrayStackWF d' base.val) ∧
      (∀ d cursor depth base o i res,
        text.val.length - cursor.val = rem →
        cursor.val ≤ text.val.length →
        d.items.val.length < cursor.val →
        d.links.val.length + d.stack.val.length < cursor.val →
        DocumentWF text d → ObjectStackPairsWF text d base.val →
        Kernel.json.Document.object_loop text d cursor depth base o i = .ok res →
        match res with
        | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
        | .inr (d', c') => LoopDonePost text d cursor base d' c' ∧ ObjectStackPairsWF text d' base.val) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    have harr : ∀ self cursor depth idx self' cursor',
        text.val.length - cursor.val = rem →
        cursor.val < text.val.length →
        self.items.val.length ≤ cursor.val →
        self.links.val.length + self.stack.val.length ≤ cursor.val →
        DocumentWF text self →
        Kernel.json.Document.array self text cursor depth = .ok (.Ok idx, self', cursor') →
        ValueOkPost text self cursor idx self' cursor' := by
      intro self cursor depth idx self' cursor' hrem hcur hit hls hwf hok
      exact document_array_step w64 hlen self cursor depth idx self' cursor'
        (fun d c dep base o i res hlt hle hit1 hls1 hwf1 hstk1 hres =>
          (ih (text.val.length - c.val) (by omega)).2.2.2.1 d c dep base o i res rfl hle hit1 hls1 hwf1 hstk1 hres)
        hcur hit hls hwf hok
    have hobj : ∀ self cursor depth idx self' cursor',
        text.val.length - cursor.val = rem →
        cursor.val < text.val.length →
        self.items.val.length ≤ cursor.val →
        self.links.val.length + self.stack.val.length ≤ cursor.val →
        DocumentWF text self →
        Kernel.json.Document.object self text cursor depth = .ok (.Ok idx, self', cursor') →
        ValueOkPost text self cursor idx self' cursor' := by
      intro self cursor depth idx self' cursor' hrem hcur hit hls hwf hok
      exact document_object_step w64 hutf8 hlen self cursor depth idx self' cursor'
        (fun d c dep base o i res hlt hle hit1 hls1 hwf1 hstk1 hres =>
          (ih (text.val.length - c.val) (by omega)).2.2.2.2 d c dep base o i res rfl hle hit1 hls1 hwf1 hstk1 hres)
        hcur hit hls hwf hok
    have hval : ∀ self cursor depth idx self' cursor',
        text.val.length - cursor.val = rem →
        cursor.val ≤ text.val.length →
        self.items.val.length ≤ cursor.val →
        self.links.val.length + self.stack.val.length ≤ cursor.val →
        DocumentWF text self →
        Kernel.json.Document.value self text cursor depth = .ok (.Ok idx, self', cursor') →
        ValueOkPost text self cursor idx self' cursor' := by
      intro self cursor depth idx self' cursor' hrem hcur hit hls hwf hok
      exact document_value_step w64 hutf8 hlen self cursor depth idx self' cursor'
        (fun d c dep idx1 d1 c1 hle hlt hit1 hls1 hwf1 ha =>
          if heq : c.val = cursor.val then
            harr d c dep idx1 d1 c1 (by omega) hlt hit1 hls1 hwf1 ha
          else
            (ih (text.val.length - c.val) (by omega)).1 d c dep idx1 d1 c1 rfl hlt hit1 hls1 hwf1 ha)
        (fun d c dep idx1 d1 c1 hle hlt hit1 hls1 hwf1 ho =>
          if heq : c.val = cursor.val then
            hobj d c dep idx1 d1 c1 (by omega) hlt hit1 hls1 hwf1 ho
          else
            (ih (text.val.length - c.val) (by omega)).2.1 d c dep idx1 d1 c1 rfl hlt hit1 hls1 hwf1 ho)
        hcur hit hls hwf hok
    have halo : ∀ d cursor depth base o i res,
        text.val.length - cursor.val = rem →
        cursor.val ≤ text.val.length →
        d.items.val.length < cursor.val →
        d.links.val.length + d.stack.val.length < cursor.val →
        DocumentWF text d → ArrayStackWF d base.val →
        Kernel.json.Document.array_loop text d cursor depth base o i = .ok res →
        match res with
        | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
        | .inr (d', c') => LoopDonePost text d cursor base d' c' ∧ ArrayStackWF d' base.val := by
      intro d cursor depth base o i res hrem hcur hit hls hwf hstk hok
      exact document_array_loop_step w64 hlen d cursor depth base o i res
        (fun self dep idx1 self1 c1 hit1 hls1 hwf1 hv =>
          hval self cursor dep idx1 self1 c1 hrem hcur hit1 hls1 hwf1 hv)
        (fun d1 c1 dep base1 o1 i1 res1 hlt hle hit1 hls1 hwf1 hstk1 hres =>
          (ih (text.val.length - c1.val) (by omega)).2.2.2.1 d1 c1 dep base1 o1 i1 res1 rfl hle hit1 hls1 hwf1 hstk1 hres)
        hcur hit hls hwf hstk hok
    have holo : ∀ d cursor depth base o i res,
        text.val.length - cursor.val = rem →
        cursor.val ≤ text.val.length →
        d.items.val.length < cursor.val →
        d.links.val.length + d.stack.val.length < cursor.val →
        DocumentWF text d → ObjectStackPairsWF text d base.val →
        Kernel.json.Document.object_loop text d cursor depth base o i = .ok res →
        match res with
        | .inl (r, _, _) => ∀ idx', r ≠ .Ok idx'
        | .inr (d', c') => LoopDonePost text d cursor base d' c' ∧ ObjectStackPairsWF text d' base.val := by
      intro d cursor depth base o i res hrem hcur hit hls hwf hstk hok
      exact document_object_loop_step w64 hutf8 hlen d cursor depth base o i res
        (fun self c dep idx1 self1 c1 hlt hle hit1 hls1 hwf1 hv =>
          (ih (text.val.length - c.val) (by omega)).2.2.1 self c dep idx1 self1 c1 rfl hle hit1 hls1 hwf1 hv)
        (fun d1 c1 dep base1 o1 i1 res1 hlt hle hit1 hls1 hwf1 hstk1 hres =>
          (ih (text.val.length - c1.val) (by omega)).2.2.2.2 d1 c1 dep base1 o1 i1 res1 rfl hle hit1 hls1 hwf1 hstk1 hres)
        hcur hit hls hwf hstk hok
    exact ⟨harr, hobj, hval, halo, holo⟩

/-- Mutual soundness of `Kernel.json.Document.value`: starting from any well-formed document
within the linear byte budget on valid UTF-8 input of length `< U32.max`, every
`.ok (.Ok idx, self', cursor')` return preserves `DocumentWF`, extends `items` and `links`
monotonically, restores `stack`, stays strictly within the byte budget, and returns an in-bounds
item index `idx`. -/
theorem json_document_value_ok_wf (w64 : System.Platform.numBits = 64)
    {text : Str} {textCs : List Char}
    (hutf8 : text.val = bytesOfChars textCs)
    (hlen : text.val.length < U32.max) :
    ∀ (self : Kernel.json.Document) (cursor depth : Std.Usize)
      (idx : Std.U32) (self' : Kernel.json.Document) (cursor' : Std.Usize),
      cursor.val ≤ text.val.length →
      self.items.val.length ≤ cursor.val →
      self.links.val.length + self.stack.val.length ≤ cursor.val →
      DocumentWF text self →
      Kernel.json.Document.value self text cursor depth = .ok (.Ok idx, self', cursor') →
      ValueOkPost text self cursor idx self' cursor' := by
  intro self cursor depth idx self' cursor' hcur hit hls hwf hok
  exact (document_mutual_wf_by_rem w64 hutf8 hlen (text.val.length - cursor.val)).2.2.1
    self cursor depth idx self' cursor' rfl hcur hit hls hwf hok

/-! ## Section 4: Top-Level `Document.parse` Invariants and Reachable Value Corollaries -/

/-- Top-level soundness of `Kernel.json.Document.parse` on any valid UTF-8 string
(`text.val = bytesOfChars textCs`): every `.ok (.Ok v, doc1)` return guarantees the strict
consumed-record length bound `text.val.length < U32.max`, binds `v = { text, doc := doc1, index }`
with `v.index < doc1.items.length`, and establishes `DocumentWF text doc1` for every installed
item in `doc1`. -/
theorem json_document_parse_ok_wf (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {text : Str} {textCs : List Char} {v : Kernel.json.Value}
    (hutf8 : text.val = bytesOfChars textCs)
    (hparse : Kernel.json.Document.parse doc text = .ok (.Ok v, doc1)) :
    text.val.length < U32.max ∧
    v.text = text ∧
    v.doc = doc1 ∧
    v.index.val < doc1.items.val.length ∧
    DocumentWF text doc1 := by
  unfold Kernel.json.Document.parse at hparse
  simp only [alloc.vec.Vec.clear, core.str.Str.as_bytes, lift, Std.bind_ok] at hparse
  erw [Std.bind_ok] at hparse
  have hcast_max : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
    rw [u32_cast_usize_eq w64 core.num.U32.MAX]
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have hlt : text.val.length < U32.max := by
    by_contra hge
    have hcmp : Slice.len text ≥ UScalar.cast .Usize core.num.U32.MAX := by
      change (UScalar.cast .Usize core.num.U32.MAX).val ≤ (Slice.len text).val
      rw [hcast_max]; change U32.max ≤ text.val.length; omega
    rw [ite_eq_left hcmp] at hparse
    obtain ⟨_, _, hparse⟩ := bind_eq_ok hparse
    cases Result.ok_injective hparse
  have hnot_ge : ¬ (Slice.len text ≥ UScalar.cast .Usize core.num.U32.MAX) := by
    change ¬ ((UScalar.cast .Usize core.num.U32.MAX).val ≤ (Slice.len text).val)
    rw [hcast_max]; change ¬ (U32.max ≤ text.val.length); omega
  rw [ite_eq_right hnot_ge] at hparse
  obtain ⟨⟨r, self1, cursor⟩, hval, hparse⟩ := bind_eq_ok hparse
  cases r with
  | Err e => cases Result.ok_injective hparse
  | Ok idx =>
    obtain ⟨c1, _, hparse⟩ := bind_eq_ok hparse
    by_cases hne : (c1 != Slice.len text) = true
    · rw [ite_eq_left hne] at hparse
      obtain ⟨_, _, hparse⟩ := bind_eq_ok hparse
      cases Result.ok_injective hparse
    · rw [ite_eq_right hne] at hparse
      have heq := Result.ok_injective hparse
      cases heq
      let emptyDoc : Kernel.json.Document := { items := .new _, links := .new _, stack := .new _ }
      have hempty_wf : DocumentWF text emptyDoc := by
        intro i it hget; simp [emptyDoc, alloc.vec.Vec.new] at hget
      obtain ⟨_, _, _, _, _, _, hwf, hidx⟩ :=
        json_document_value_ok_wf w64 hutf8 hlt emptyDoc 0#usize 0#usize idx doc1 cursor
          (Nat.zero_le _) (by simp [emptyDoc, alloc.vec.Vec.new])
          (by simp [emptyDoc, alloc.vec.Vec.new]) hempty_wf hval
      exact ⟨hlt, rfl, rfl, hidx, hwf⟩

/-- Dichotomy for any value `w` pointing into a well-formed document `DocumentWF text doc`:
either `w` is an object satisfying `ObjectMembersWF w ms` with pairwise-distinct decoded keys
(`Nodup`) and all child values pointing into `doc`, or `w` satisfies `NonObjectWF w`. -/
theorem documentWF_value_dichotomy {text : Str} {doc : Kernel.json.Document}
    (hwf : DocumentWF text doc) {w : Kernel.json.Value}
    (htext : w.text = text) (hdoc : w.doc = doc) (hidx : w.index.val < doc.items.val.length) :
    (∃ ms : List (String × Kernel.json.Value),
      ObjectMembersWF w ms ∧
      (ms.map Prod.fst).Nodup ∧
      ∀ k child, (k, child) ∈ ms →
        child.text = text ∧ child.doc = doc ∧ child.index.val < doc.items.val.length) ∨
    NonObjectWF w := by
  have hget : doc.items.val[w.index.val]? = some (doc.items.val[w.index.val]'hidx) :=
    List.getElem?_eq_getElem hidx
  have hitem_wf := hwf w.index.val _ hget
  cases hcase : doc.items.val[w.index.val]'hidx with
  | Object first len =>
    rw [hcase] at hget hitem_wf
    obtain ⟨hlen, ks, hklen, hnodup, hmem⟩ := hitem_wf
    let ms : List (String × Kernel.json.Value) :=
      (List.finRange len.val).map fun p =>
        let vIdx := doc.links.val[first.val + 2 * p.val + 1]'(by omega)
        (String.ofList (ks[p.val]'(by omega)), { text := w.text, doc := w.doc, index := vIdx })
    have hms_len : ms.length = len.val := by simp [ms]
    have hms_fst : ms.map Prod.fst = ks.map String.ofList := by
      apply List.ext_getElem (by simp [ms, hklen])
      intro p hp1 hp2
      simp [ms]
    left
    refine ⟨ms, ⟨first, len, by rw [hdoc]; exact hget, by rw [hdoc]; exact hlen, hms_len, ?_⟩,
      by rw [hms_fst]; exact hnodup, ?_⟩
    · intro p hp
      obtain ⟨kIdx, vIdx, kItem, kChars, hks, hk, hv, hki, hscan, hvlt⟩ := hmem p hp
      have hv_eq : doc.links.val[first.val + 2 * p + 1]'(by omega) = vIdx := by
        have h1 := List.getElem?_eq_getElem (by omega : first.val + 2 * p + 1 < doc.links.val.length)
        rw [hv] at h1
        exact (Option.some.inj h1).symm
      have hk_eq : ks[p]'(by omega) = kChars := by
        have h1 := List.getElem?_eq_getElem (by omega : p < ks.length)
        rw [hks] at h1
        exact (Option.some.inj h1).symm
      refine ⟨kIdx, vIdx, kItem, kChars,
        by rw [hdoc]; exact hk, by rw [hdoc]; exact hv, by rw [hdoc]; exact hki,
        by rw [htext]; exact hscan, by rw [hdoc]; exact hvlt, ?_⟩
      have hget_ms : ms[p]? = some (ms[p]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [hget_ms]
      simp [ms, hv_eq, hk_eq]
    · intro k child hchild
      simp only [ms, List.mem_map, List.mem_finRange, true_and] at hchild
      obtain ⟨p, hp_eq⟩ := hchild
      have hchild_eq := congrArg Prod.snd hp_eq
      subst hchild_eq
      obtain ⟨_, vIdx, _, _, _, _, hv, _, _, hvlt⟩ := hmem p.val p.isLt
      have hv_eq : doc.links.val[first.val + 2 * p.val + 1]'(by omega) = vIdx := by
        have h1 := List.getElem?_eq_getElem (by omega : first.val + 2 * p.val + 1 < doc.links.val.length)
        rw [hv] at h1
        exact (Option.some.inj h1).symm
      exact ⟨htext, hdoc, by simp [hv_eq, hvlt]⟩
  | Null | Bool _ | Number _ _ | String _ _ _ | Array _ _ =>
    rw [hcase] at hget
    right
    exact ⟨_, by rw [hdoc]; exact hget, fun _ _ h => by cases h⟩

/-- Every `Item.String` value in a well-formed document satisfies `ValueScannedString`. -/
theorem documentWF_value_string {text : Str} {doc : Kernel.json.Document}
    (hwf : DocumentWF text doc) {w : Kernel.json.Value}
    (htext : w.text = text) (hdoc : w.doc = doc)
    {s e : Std.U32} {esc : Bool}
    (hitem : w.doc.items.val[w.index.val]? = some (.String s e esc)) :
    ∃ chars : List Char, ValueScannedString w chars := by
  have hget : doc.items.val[w.index.val]? = some (.String s e esc) := hdoc ▸ hitem
  obtain ⟨chars, hscan⟩ := hwf w.index.val (.String s e esc) hget
  exact ⟨chars, .String s e esc, hitem, htext.symm ▸ hscan⟩

/-- Every `Item.Number` value in a well-formed document carries its `Kernel.json.number` scanner
witness, satisfies `NumberSliceAt`, `raw ≠ []`, and `JsonNumberGrammar raw`, and connects directly
to `CanonicalNatDigits`, `ValueNaturalDigits`, and `Kernel.ingest.index` without panicking. -/
theorem documentWF_value_number (w64 : System.Platform.numBits = 64)
    {text : Str} {doc : Kernel.json.Document}
    (hwf : DocumentWF text doc) {w : Kernel.json.Value}
    (htext : w.text = text) (hdoc : w.doc = doc)
    {s e : Std.U32}
    (hitem : w.doc.items.val[w.index.val]? = some (.Number s e)) :
    ∃ (c c' : Std.Usize) (raw : List Std.U8),
      c.val = s.val ∧
      c'.val = e.val ∧
      Kernel.json.number text c = .ok (.Ok (s, e), c') ∧
      NumberSliceAt text (.Number s e) raw ∧
      raw ≠ [] ∧
      JsonNumberGrammar raw ∧
      ((∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57) →
        CanonicalNatDigits raw ∧
        ValueNaturalDigits w raw ∧
        ∃ idx : Kernel.ingest.Index,
          Kernel.ingest.index w = .ok (.Ok idx) ∧
          indexToNat idx = natOfDigitBytes raw) ∧
      ((∃ b ∈ raw, ¬ (48 ≤ b.val ∧ b.val ≤ 57)) →
        (∃ err, Kernel.json.Value.natural_digits w = .ok (.Err err)) ∧
        (∃ err, Kernel.ingest.index w = .ok (.Err err))) := by
  have hget : doc.items.val[w.index.val]? = some (.Number s e) := hdoc ▸ hitem
  obtain ⟨c, c', raw, hc, hc', hnum, hns, hne, p, hpv, hraw⟩ := hwf w.index.val (.Number s e) hget
  have hns_w : NumberSliceAt w.text (.Number s e) raw := htext.symm ▸ hns
  refine ⟨c, c', raw, hc, hc', hnum, hns, hne, ⟨p, hpv, hraw⟩, ?_, ?_⟩
  · intro hall
    have hnat : p.isNatural = true := (p.all_digits_iff_isNatural hpv).mp (hraw ▸ hall)
    have hcan : CanonicalNatDigits raw := hraw.symm ▸ (p.canonical_of_isNatural hpv hnat).2
    have hvnd : ValueNaturalDigits w raw := ⟨s, e, hitem, hns_w, hne, hall⟩
    obtain ⟨idx, hidx, hval, _, _⟩ := ingest_index_of_valueNaturalDigits w64 hvnd
    exact ⟨hcan, hvnd, idx, hidx, hval⟩
  · intro hbad
    exact ⟨(json_value_natural_digits_spec w64 hitem hns_w).2 hbad,
      ingest_index_rejects_non_digit w64 hitem hns_w hbad⟩

/-- Inversion of `Kernel.ingest.index` on any value in a well-formed document: whenever
`Kernel.ingest.index w = .ok (.Ok idx)`, `w` is an `Item.Number` whose byte slice satisfies
`ValueNaturalDigits w raw`, `CanonicalNatDigits raw`, and `indexToNat idx = natOfDigitBytes raw`. -/
theorem documentWF_ingest_index_sound (w64 : System.Platform.numBits = 64)
    {text : Str} {doc : Kernel.json.Document}
    (hwf : DocumentWF text doc) {w : Kernel.json.Value}
    (htext : w.text = text) (hdoc : w.doc = doc) (hidx_lt : w.index.val < doc.items.val.length)
    {idx : Kernel.ingest.Index}
    (hok : Kernel.ingest.index w = .ok (.Ok idx)) :
    ∃ raw : List Std.U8,
      ValueNaturalDigits w raw ∧
      CanonicalNatDigits raw ∧
      indexToNat idx = natOfDigitBytes raw := by
  have hget : w.doc.items.val[w.index.val]? = some (doc.items.val[w.index.val]'hidx_lt) := by
    rw [hdoc]; exact List.getElem?_eq_getElem hidx_lt
  cases hcase : doc.items.val[w.index.val]'hidx_lt with
  | Number s e =>
    rw [hcase] at hget
    obtain ⟨_, _, raw, _, _, _, _, _, _, hnat, hbad⟩ :=
      documentWF_value_number w64 hwf htext hdoc hget
    have hall : ∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57 := by
      by_contra hnot
      have hex : ∃ b ∈ raw, ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
        by_contra hno; exact hnot (fun b hb => by by_contra hnb; exact hno ⟨b, hb, hnb⟩)
      obtain ⟨err, herr⟩ := (hbad hex).2
      rw [herr] at hok; cases Result.ok_injective hok
    obtain ⟨hcan, hvnd, idx', hidx', hval'⟩ := hnat hall
    have heq := Result.ok_injective (hok.symm.trans hidx')
    cases heq
    exact ⟨raw, hvnd, hcan, hval'⟩
  | Null | Bool _ | String _ _ _ | Array _ _ | Object _ _ =>
    rw [hcase] at hget
    obtain ⟨err, herr⟩ := ingest_index_rejects_non_number w64 hget (fun _ _ h => by cases h)
    rw [herr] at hok; cases Result.ok_injective hok

/-- Inversion of `Kernel.json.Value.as_str` on any value in a well-formed document: whenever
`Kernel.json.Value.as_str w = .ok (.Ok cow)`, `w` satisfies `ValueScannedString w chars`. -/
theorem documentWF_value_as_str_sound (w64 : System.Platform.numBits = 64)
    {text : Str} {doc : Kernel.json.Document}
    (hwf : DocumentWF text doc) {w : Kernel.json.Value}
    (htext : w.text = text) (hdoc : w.doc = doc) (hidx_lt : w.index.val < doc.items.val.length)
    {cow : Kernel.alloc.borrow.Cow Str String}
    (hok : Kernel.json.Value.as_str w = .ok (.Ok cow)) :
    ∃ chars : List Char, ValueScannedString w chars := by
  have hget : w.doc.items.val[w.index.val]? = some (doc.items.val[w.index.val]'hidx_lt) := by
    rw [hdoc]; exact List.getElem?_eq_getElem hidx_lt
  cases hcase : doc.items.val[w.index.val]'hidx_lt with
  | String s e esc =>
    rw [hcase] at hget
    exact documentWF_value_string hwf htext hdoc hget
  | Null | Bool _ | Number _ _ | Array _ _ | Object _ _ =>
    rw [hcase] at hget
    obtain ⟨err, herr⟩ := json_value_as_str_rejects_non_string w64 hget (fun _ _ _ h => by cases h)
    rw [herr] at hok; cases Result.ok_injective hok

/-- Every `Item.Array` value in a well-formed document has all element indices in bounds of
`doc.items`. -/
theorem documentWF_value_array {text : Str} {doc : Kernel.json.Document}
    (hwf : DocumentWF text doc) {w : Kernel.json.Value}
    (hdoc : w.doc = doc) {first len : Std.U32}
    (hitem : w.doc.items.val[w.index.val]? = some (.Array first len)) :
    first.val + len.val ≤ doc.links.val.length ∧
    ∀ p, p < len.val →
      ∃ eIdx : Std.U32,
        doc.links.val[first.val + p]? = some eIdx ∧
        eIdx.val < doc.items.val.length := by
  have hget : doc.items.val[w.index.val]? = some (.Array first len) := hdoc ▸ hitem
  exact hwf w.index.val (.Array first len) hget

/-! ## Section 5: Premise-Free Composition with `Reader.Records` -/

private theorem ingest_decode_ok_parse_inv
    {doc doc1 : Kernel.json.Document} {line : Str} {rec : Kernel.ingest.Record}
    (hok : Kernel.ingest.decode doc line = .ok (.Ok rec, doc1)) :
    ∃ v : Kernel.json.Value, Kernel.json.Document.parse doc line = .ok (.Ok v, doc1) := by
  unfold Kernel.ingest.decode at hok
  obtain ⟨⟨r, doc'⟩, hparse, hok⟩ := bind_eq_ok hok
  cases r with
  | Err e =>
    dsimp only at hok
    cases Result.ok_injective hok
  | Ok v =>
    have hdoc_eq : doc' = doc1 := by
      dsimp only at hok
      obtain ⟨oIn, _, hok⟩ := bind_eq_ok hok
      obtain ⟨oIl, _, hok⟩ := bind_eq_ok hok
      obtain ⟨o2, _, hok⟩ := bind_eq_ok hok
      obtain ⟨oIe, _, hok⟩ := bind_eq_ok hok
      obtain ⟨o4, _, hok⟩ := bind_eq_ok hok
      obtain ⟨o5, _, hok⟩ := bind_eq_ok hok
      obtain ⟨kind, _, hok⟩ := bind_eq_ok hok
      cases o4 with
      | none =>
        have h := Result.ok_injective hok; cases h; rfl
      | some v1 =>
        dsimp only at hok
        obtain ⟨vlen, _, hok⟩ := bind_eq_ok hok
        by_cases hne : (vlen != 2#usize) = true
        · rw [ite_eq_left hne] at hok
          obtain ⟨_, _, hok⟩ := bind_eq_ok hok
          cases Result.ok_injective hok
        · rw [ite_eq_right hne] at hok
          obtain ⟨rIdx, _, hok⟩ := bind_eq_ok hok
          cases rIdx with
          | Err e => cases Result.ok_injective hok
          | Ok idx =>
            dsimp only at hok
            split at hok
            · -- kind = 0 (Name)
              obtain ⟨o6, _, hok⟩ := bind_eq_ok hok
              obtain ⟨s, hs, hok⟩ := bind_eq_ok hok
              cases s with
              | inl p =>
                rcases p with ⟨v2, part⟩
                dsimp only at hok
                obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
                cases r2 with
                | Ok _ => have h := Result.ok_injective hok; cases h; rfl
                | Err _ => cases Result.ok_injective hok
              | inr p =>
                have hp := Result.ok_injective hok
                subst hp
                cases o6 with
                | none =>
                  dsimp only at hs
                  obtain ⟨o7, _, hs⟩ := bind_eq_ok hs
                  cases o7 with
                  | none =>
                    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                    cases Sum.inr.inj (Result.ok_injective hs)
                  | some v2 =>
                    dsimp only [lift] at hs; rw [Std.bind_ok] at hs
                    obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                    cases r2 with
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                    | Ok v3 =>
                      obtain ⟨r3, _, hs⟩ := bind_eq_ok hs
                      cases r3 with
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                      | Ok v4 =>
                        obtain ⟨r4, _, hs⟩ := bind_eq_ok hs
                        cases r4 with
                        | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                        | Ok val1 =>
                          obtain ⟨i1, _, hs⟩ := bind_eq_ok hs
                          obtain ⟨r5, _, hs⟩ := bind_eq_ok hs
                          cases r5 with
                          | Ok _ => cases Result.ok_injective hs
                          | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                | some v2 =>
                  dsimp only [lift] at hs; rw [Std.bind_ok] at hs
                  obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                  cases r2 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                  | Ok v3 =>
                    obtain ⟨r3, _, hs⟩ := bind_eq_ok hs
                    cases r3 with
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                    | Ok v4 =>
                      obtain ⟨r4, _, hs⟩ := bind_eq_ok hs
                      cases r4 with
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                      | Ok v5 =>
                        obtain ⟨r5, _, hs⟩ := bind_eq_ok hs
                        cases r5 with
                        | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                        | Ok val1 =>
                          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                          cases Result.ok_injective hs
            · -- kind = 1 (Level)
              obtain ⟨o6, _, hok⟩ := bind_eq_ok hok
              obtain ⟨s, hs, hok⟩ := bind_eq_ok hok
              cases s with
              | inl _ => have h := Result.ok_injective hok; cases h; rfl
              | inr p =>
                have hp := Result.ok_injective hok
                subst hp
                cases o6 with
                | some v2 =>
                  obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                  cases r2 with
                  | Ok _ => cases Result.ok_injective hs
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                | none =>
                  dsimp only at hs
                  obtain ⟨o7, _, hs⟩ := bind_eq_ok hs
                  cases o7 with
                  | some v2 =>
                    obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                    cases r2 with
                    | Ok _ => cases Result.ok_injective hs
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                  | none =>
                    obtain ⟨o8, _, hs⟩ := bind_eq_ok hs
                    cases o8 with
                    | some v2 =>
                      obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                      cases r2 with
                      | Ok _ => cases Result.ok_injective hs
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                    | none =>
                      obtain ⟨o9, _, hs⟩ := bind_eq_ok hs
                      cases o9 with
                      | none =>
                        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                        cases Sum.inr.inj (Result.ok_injective hs)
                      | some v2 =>
                        obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                        cases r2 with
                        | Ok _ => cases Result.ok_injective hs
                        | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
            · -- kind = 2 (Expr)
              obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
              cases r2 with
              | Ok _ => have h := Result.ok_injective hok; cases h; rfl
              | Err _ => cases Result.ok_injective hok
    exact ⟨v, hdoc_eq ▸ hparse⟩

/-- `Kernel.ingest.decode` concretely rejects any line of length `≥ U32.max` (including exact
equality `line.val.length = U32.max`), retaining the consumed-record guard through `ingest.decode`. -/
theorem ingest_decode_rejects_ge_u32_max (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (line : Str) (hge : U32.max ≤ line.val.length) :
    ∃ err doc', Kernel.ingest.decode doc line = .ok (.Err err, doc') := by
  obtain ⟨err, doc', hparse⟩ := json_document_parse_rejects_ge_u32_max w64 doc line hge
  exact ⟨err, doc', ingest_decode_parse_err hparse⟩

/-- Premise-free soundness of `Kernel.ingest.decode` producing `.Name idIdx preIdx (.Str s)`
on any valid UTF-8 line: discharges `Document.parse`, `ObjectMembersWF` (both outer and inner),
`ValueNaturalDigits` + `CanonicalNatDigits` (for both `"in"` and `"pre"`), and `ValueScannedString`
(for `"str"`), proving `line.val.length < U32.max` and exact decoded bytes/indices without
assuming any document-invariant hypotheses. -/
theorem ingest_decode_name_str_sound_of_utf8 (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {idIdx preIdx : Kernel.ingest.Index} {s : Str}
    (hutf8 : line.val = bytesOfChars textCs)
    (hok : Kernel.ingest.decode doc line = .ok (.Ok (.Name idIdx preIdx (.Str s)), doc1)) :
    line.val.length < U32.max ∧
    ∃ (v : Kernel.json.Value) (ms innerMs : List (String × Kernel.json.Value))
      (vIn vStrObj vPre vStr : Kernel.json.Value)
      (rawIn rawPre : List Std.U8) (chars : List Char),
      Kernel.json.Document.parse doc line = .ok (.Ok v, doc1) ∧
      DocumentWF line doc1 ∧
      ObjectMembersWF v ms ∧
      (ms.map Prod.fst).Perm ["in", "str"] ∧
      (ms.map Prod.fst).Nodup ∧
      ("in", vIn) ∈ ms ∧
      ("str", vStrObj) ∈ ms ∧
      ValueNaturalDigits vIn rawIn ∧
      CanonicalNatDigits rawIn ∧
      indexToNat idIdx = natOfDigitBytes rawIn ∧
      ObjectMembersWF vStrObj innerMs ∧
      (innerMs.map Prod.fst).Perm ["pre", "str"] ∧
      (innerMs.map Prod.fst).Nodup ∧
      ("pre", vPre) ∈ innerMs ∧
      ("str", vStr) ∈ innerMs ∧
      ValueNaturalDigits vPre rawPre ∧
      CanonicalNatDigits rawPre ∧
      indexToNat preIdx = natOfDigitBytes rawPre ∧
      ValueScannedString vStr chars ∧
      s.val = bytesOfChars chars := by
  obtain ⟨v, hparse⟩ := ingest_decode_ok_parse_inv hok
  obtain ⟨hlt, hv_text, hv_doc, hv_idx, hwf⟩ := json_document_parse_ok_wf w64 hutf8 hparse
  rcases documentWF_value_dichotomy hwf hv_text hv_doc hv_idx with
    ⟨ms, hms_wf, _, hms_child⟩ | hnonobj
  · obtain ⟨_, hperm, hnodup, vIn, vStrObj, hIn_mem, hStr_mem, hIn_idx, hStr_not_nonobj, hInner⟩ :=
      ingest_decode_name_str_sound w64 hparse hms_wf hok
    obtain ⟨hvIn_t, hvIn_d, hvIn_i⟩ := hms_child "in" vIn hIn_mem
    obtain ⟨hvStr_t, hvStr_d, hvStr_i⟩ := hms_child "str" vStrObj hStr_mem
    obtain ⟨rawIn, hvndIn, hcanIn, hvalIn⟩ :=
      documentWF_ingest_index_sound w64 hwf hvIn_t hvIn_d hvIn_i hIn_idx
    rcases documentWF_value_dichotomy hwf hvStr_t hvStr_d hvStr_i with
      ⟨innerMs, hinner_wf, _, hinner_child⟩ | hinner_nonobj
    · obtain ⟨_, hperm_i, hnodup_i, vPre, vStr, hPre_mem, hStrV_mem, hPre_idx,
        ⟨cow, hcow_as, _⟩, hstr_bytes⟩ := hInner innerMs hinner_wf
      obtain ⟨hvPre_t, hvPre_d, hvPre_i⟩ := hinner_child "pre" vPre hPre_mem
      obtain ⟨hvStrV_t, hvStrV_d, hvStrV_i⟩ := hinner_child "str" vStr hStrV_mem
      obtain ⟨rawPre, hvndPre, hcanPre, hvalPre⟩ :=
        documentWF_ingest_index_sound w64 hwf hvPre_t hvPre_d hvPre_i hPre_idx
      obtain ⟨chars, hscan_str⟩ :=
        documentWF_value_as_str_sound w64 hwf hvStrV_t hvStrV_d hvStrV_i hcow_as
      exact ⟨hlt, v, ms, innerMs, vIn, vStrObj, vPre, vStr, rawIn, rawPre, chars,
        hparse, hwf, hms_wf, hperm, hnodup, hIn_mem, hStr_mem, hvndIn, hcanIn, hvalIn,
        hinner_wf, hperm_i, hnodup_i, hPre_mem, hStrV_mem, hvndPre, hcanPre, hvalPre,
        hscan_str, hstr_bytes chars hscan_str⟩
    · exact absurd hinner_nonobj hStr_not_nonobj
  · have hother := ingest_decode_other_of_non_object w64 hparse hnonobj
    rw [hother] at hok; cases Result.ok_injective hok

/-- Premise-free soundness of `Kernel.ingest.decode` producing `.Expr idIdx (.Str s)` (`strVal`)
on any valid UTF-8 line: discharges `Document.parse`, `ObjectMembersWF`, `ValueNaturalDigits` +
`CanonicalNatDigits` (for `"ie"`), and `ValueScannedString` (for `"strVal"`), proving
`line.val.length < U32.max` and exact decoded bytes/index without assuming any document-invariant
hypotheses. -/
theorem ingest_decode_strVal_sound_of_utf8 (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {idIdx : Kernel.ingest.Index} {s : Str}
    (hutf8 : line.val = bytesOfChars textCs)
    (hok : Kernel.ingest.decode doc line = .ok (.Ok (.Expr idIdx (.Str s)), doc1)) :
    line.val.length < U32.max ∧
    ∃ (v : Kernel.json.Value) (ms : List (String × Kernel.json.Value))
      (vIe vStr : Kernel.json.Value) (rawIe : List Std.U8) (chars : List Char),
      Kernel.json.Document.parse doc line = .ok (.Ok v, doc1) ∧
      DocumentWF line doc1 ∧
      ObjectMembersWF v ms ∧
      (ms.map Prod.fst).Perm ["ie", "strVal"] ∧
      (ms.map Prod.fst).Nodup ∧
      (∀ w, ("in", w) ∉ ms) ∧
      (∀ w, ("il", w) ∉ ms) ∧
      ("ie", vIe) ∈ ms ∧
      ("strVal", vStr) ∈ ms ∧
      ValueNaturalDigits vIe rawIe ∧
      CanonicalNatDigits rawIe ∧
      indexToNat idIdx = natOfDigitBytes rawIe ∧
      ValueScannedString vStr chars ∧
      s.val = bytesOfChars chars := by
  obtain ⟨v, hparse⟩ := ingest_decode_ok_parse_inv hok
  obtain ⟨hlt, hv_text, hv_doc, hv_idx, hwf⟩ := json_document_parse_ok_wf w64 hutf8 hparse
  rcases documentWF_value_dichotomy hwf hv_text hv_doc hv_idx with
    ⟨ms, hms_wf, _, hms_child⟩ | hnonobj
  · obtain ⟨_, hperm, hnodup, hnoIn, hnoIl, vIe, vStr, hIe_mem, hStr_mem, hIe_idx,
      ⟨cow, hcow_as, _⟩, hstr_bytes⟩ :=
      ingest_decode_strVal_sound w64 hparse hms_wf hok
    obtain ⟨hvIe_t, hvIe_d, hvIe_i⟩ := hms_child "ie" vIe hIe_mem
    obtain ⟨hvStr_t, hvStr_d, hvStr_i⟩ := hms_child "strVal" vStr hStr_mem
    obtain ⟨rawIe, hvndIe, hcanIe, hvalIe⟩ :=
      documentWF_ingest_index_sound w64 hwf hvIe_t hvIe_d hvIe_i hIe_idx
    obtain ⟨chars, hscan_str⟩ :=
      documentWF_value_as_str_sound w64 hwf hvStr_t hvStr_d hvStr_i hcow_as
    exact ⟨hlt, v, ms, vIe, vStr, rawIe, chars,
      hparse, hwf, hms_wf, hperm, hnodup, hnoIn, hnoIl, hIe_mem, hStr_mem,
      hvndIe, hcanIe, hvalIe, hscan_str, hstr_bytes chars hscan_str⟩
  · have hother := ingest_decode_other_of_non_object w64 hparse hnonobj
    rw [hother] at hok; cases Result.ok_injective hok

/-- Premise-free non-object rejection for `Kernel.parse.Input.record`: whenever `Document.parse`
on valid UTF-8 input succeeds with a root item that is not `Item.Object`, `parse.Input.record`
concretely returns `.ok (.Err _, self)`. -/
theorem parse_input_record_rejects_non_object_of_parse (w64 : System.Platform.numBits = 64)
    (self : Kernel.parse.Input) {doc doc1 : Kernel.json.Document} {text : Str} {textCs : List Char}
    {v : Kernel.json.Value} (hutf8 : text.val = bytesOfChars textCs)
    (hparse : Kernel.json.Document.parse doc text = .ok (.Ok v, doc1))
    (hnot_obj : ∀ first len, doc1.items.val[v.index.val]? ≠ some (.Object first len)) :
    ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self) := by
  obtain ⟨_, hv_text, hv_doc, hv_idx, hwf⟩ := json_document_parse_ok_wf w64 hutf8 hparse
  have hnonobj : NonObjectWF v := by
    refine ⟨doc1.items.val[v.index.val]'hv_idx,
      by rw [hv_doc]; exact List.getElem?_eq_getElem hv_idx, ?_⟩
    intro first len heq
    have hget := List.getElem?_eq_getElem hv_idx
    rw [heq] at hget
    exact hnot_obj first len hget
  exact parse_input_record_rejects_non_object w64 self hnonobj

/-- Premise-free non-object rejection for `Kernel.parse.metadata`: whenever `Document.parse`
on valid UTF-8 input succeeds with a root item that is not `Item.Object`, `parse.metadata`
concretely returns `.ok (.Err _)`. -/
theorem parse_metadata_rejects_non_object_of_parse (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {text : Str} {textCs : List Char}
    {v : Kernel.json.Value} (hutf8 : text.val = bytesOfChars textCs)
    (hparse : Kernel.json.Document.parse doc text = .ok (.Ok v, doc1))
    (hnot_obj : ∀ first len, doc1.items.val[v.index.val]? ≠ some (.Object first len)) :
    ∃ err, Kernel.parse.metadata (.Other v) = .ok (.Err err) := by
  obtain ⟨_, hv_text, hv_doc, hv_idx, hwf⟩ := json_document_parse_ok_wf w64 hutf8 hparse
  have hnonobj : NonObjectWF v := by
    refine ⟨doc1.items.val[v.index.val]'hv_idx,
      by rw [hv_doc]; exact List.getElem?_eq_getElem hv_idx, ?_⟩
    intro first len heq
    have hget := List.getElem?_eq_getElem hv_idx
    rw [heq] at hget
    exact hnot_obj first len hget
  exact parse_metadata_rejects_non_object w64 hnonobj

/-! ## Section 6: Reachable Concrete End-to-End Controls on `toStr` Inputs -/

private theorem u32_bound_short_doc (s : String) (h : s.toByteArray.size ≤ 64) :
    s.toByteArray.size ≤ U32.max := by
  have := u32_max_val; omega

private theorem toStr_bytes_eq (s : String) (h : s.toByteArray.size ≤ 64)
    (bs : List Std.U8) (hbs : bytesOfChars s.toList = bs) :
    (toStr s).val = bs := by
  rw [toStr_val s (u32_bound_short_doc s h), hbs]

/-- Appending an element to a vector of length below `U32.max` succeeds and adds exactly that
element at the end. -/
theorem vec_push_ok_of_lt {T : Type _} (v : alloc.vec.Vec T) (x : T)
    (hlt : v.val.length < U32.max) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = .ok v' ∧ v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have hcond : (decide (v.val.length + 1 ≤ U32.max) ||
      decide (v.val.length + 1 ≤ Usize.max)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (by omega)
  dsimp only
  rw [dite_eq_left hcond]
  refine ⟨_, rfl, ?_⟩
  simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.concat_eq_append]

private theorem extendLoop_drain_of_lt :
    ∀ (rem : List Std.U32) (acc : alloc.vec.Vec Std.U32),
      acc.val.length + rem.length < U32.max →
      ∃ out : alloc.vec.Vec Std.U32,
        StdModel.extendLoop (StdModel.drainIterator Std.U32 alloc.alloc.Global)
          ({ remaining := rem } : alloc.vec.drain.Drain Std.U32 alloc.alloc.Global) acc = .ok out ∧
        out.val = acc.val ++ rem
  | [], acc, _ => by
    refine ⟨acc, ?_, by simp⟩
    rw [StdModel.extendLoop.eq_def]
    have hnext : (StdModel.drainIterator Std.U32 alloc.alloc.Global).next
        ({ remaining := [] } : alloc.vec.drain.Drain Std.U32 alloc.alloc.Global) =
        .ok (none, { remaining := [] }) := rfl
    rw [hnext, Std.bind_ok]
    rfl
  | x :: xs, acc, hlt => by
    obtain ⟨acc1, hpush, hacc1⟩ := vec_push_ok_of_lt acc x (by simp at hlt; omega)
    obtain ⟨out, hrec, hout⟩ := extendLoop_drain_of_lt xs acc1 (by
      rw [hacc1, List.length_append]; simp at hlt ⊢; omega)
    refine ⟨out, ?_, by rw [hout, hacc1, List.append_assoc]; rfl⟩
    rw [StdModel.extendLoop.eq_def]
    have hnext : (StdModel.drainIterator Std.U32 alloc.alloc.Global).next
        ({ remaining := x :: xs } : alloc.vec.drain.Drain Std.U32 alloc.alloc.Global) =
        .ok (some x, { remaining := xs }) := rfl
    rw [hnext, Std.bind_ok]
    change (do
      let acc' ← alloc.vec.Vec.push acc x
      StdModel.extendLoop (StdModel.drainIterator Std.U32 alloc.alloc.Global)
        { remaining := xs } acc') = _
    rw [hpush, Std.bind_tc_ok]
    exact hrec

private theorem bind_eq_of_ok {α β : Type _} {e : Result α} {x : α} {f : α → Result β} {r : Result β}
    (he : e = .ok x) (hf : f x = r) : Std.bind e f = r := by
  rw [he, Std.bind_ok, hf]

/-- With a valid stack base and combined link and stack length below `U32.max`, closing a
container appends the stack suffix to the links, preserves the stack prefix and items, and returns
the first link offset and number of appended slots. -/
theorem json_document_close_ok_of_lt
    (self : Kernel.json.Document) (base : Std.Usize)
    (hbase : base.val ≤ self.stack.val.length)
    (hbound : self.links.val.length + self.stack.val.length < U32.max) :
    ∃ (first len : Std.U32) (self1 : Kernel.json.Document),
      Kernel.json.Document.close self base = .ok ((first, len), self1) ∧
      self1.items = self.items ∧
      self1.links.val = self.links.val ++ self.stack.val.drop base.val ∧
      self1.stack.val = self.stack.val.take base.val ∧
      first.val = self.links.val.length ∧
      len.val = self.stack.val.length - base.val := by
  have hcond : base.val ≤ (alloc.vec.Vec.len self.stack).val ∧
      (alloc.vec.Vec.len self.stack).val ≤ self.stack.val.length := by
    simp only [alloc.vec.Vec.len]; exact ⟨hbase, Nat.le_refl _⟩
  have hslen : (alloc.vec.Vec.len self.stack).val = self.stack.val.length := rfl
  obtain ⟨v1, hv1, _⟩ := extendLoop_drain_of_lt (self.stack.val.drop base.val) self.links (by
    rw [List.length_drop]; omega)
  let first := UScalar.cast .U32 (alloc.vec.Vec.len self.links)
  let len := Std.U32.wrapping_sub (UScalar.cast .U32 (alloc.vec.Vec.len v1)) first
  let v_rem : alloc.vec.Vec Std.U32 :=
    alloc.vec.Vec.from (self.stack.val.take base.val ++ self.stack.val.drop (alloc.vec.Vec.len self.stack).val)
      (by have := self.stack.property; simp only [List.length_append, List.length_take, List.length_drop]; omega)
  let self1 : Kernel.json.Document := { self with links := v1, stack := v_rem }
  have hok : Kernel.json.Document.close self base = .ok ((first, len), self1) := by
    unfold Kernel.json.Document.close
    dsimp only [lift]
    rw [Std.bind_ok]
    refine bind_eq_of_ok
        (x := (({ remaining := (self.stack.val.take (alloc.vec.Vec.len self.stack).val).drop base.val } :
          alloc.vec.drain.Drain Std.U32 alloc.alloc.Global), v_rem))
        ?_
        (bind_eq_of_ok (x := v1) ?_
          (bind_eq_of_ok rfl (bind_eq_of_ok rfl rfl)))
    · unfold alloc.vec.Vec.drain
      simp only [core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
        core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound, Std.bind_ok]
      rw [dite_eq_left hcond]
    · unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
        core.iter.traits.collect.IntoIterator.Blanket
        core.iter.traits.collect.IntoIterator.Blanket.into_iter
      refine bind_eq_of_ok rfl ?_
      rw [hslen, List.take_length]
      exact hv1
  obtain ⟨hi, hl, hst, hf, hln⟩ := json_document_close_ok_inv hbase hbound hok
  exact ⟨first, len, self1, hok, hi, hl, hst, hf, hln⟩

/-- When skipping whitespace reaches an opening brace, value parsing returns the object parser's
result, document and cursor, including a reported JSON error. -/
theorem document_value_dispatch_object
    (self : Kernel.json.Document) (text : Slice Std.U8) (cursor depth c1 : Std.Usize)
    {res : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.json.Document × Std.Usize}
    (hskip : Kernel.json.skip_whitespace text cursor = .ok c1)
    (hb : text.val[c1.val]? = some 123#u8)
    (hobj : Kernel.json.Document.object self text c1 depth = .ok res) :
    Kernel.json.Document.value self text cursor depth = .ok res := by
  rw [Kernel.json.Document.value.eq_def]
  refine bind_eq_of_ok hskip (bind_eq_of_ok (by rw [slice_get_usize_eq, hb]) ?_)
  dsimp only
  rcases res with ⟨r, self1, c2⟩
  split
  · exact bind_eq_of_ok (bind_eq_of_ok hobj rfl) rfl
  all_goals
    exfalso
    first
    | exact ‹123#u8 = UScalar.mk (ty := .U8) 123#8 → False› (UScalar.eq_of_val_eq rfl)
    | (rename_i h; exact absurd (congrArg UScalar.val h) (by decide))

private theorem document_value_dispatch_array
    (self : Kernel.json.Document) (text : Slice Std.U8) (cursor depth c1 : Std.Usize)
    {res : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.json.Document × Std.Usize}
    (hskip : Kernel.json.skip_whitespace text cursor = .ok c1)
    (hb : text.val[c1.val]? = some 91#u8)
    (harr : Kernel.json.Document.array self text c1 depth = .ok res) :
    Kernel.json.Document.value self text cursor depth = .ok res := by
  rw [Kernel.json.Document.value.eq_def]
  refine bind_eq_of_ok hskip (bind_eq_of_ok (by rw [slice_get_usize_eq, hb]) ?_)
  dsimp only
  rcases res with ⟨r, self1, c2⟩
  split
  · exfalso; rename_i h; exact absurd (congrArg UScalar.val h) (by decide)
  · exact bind_eq_of_ok (bind_eq_of_ok harr rfl) rfl
  all_goals
    exfalso
    first
    | exact ‹91#u8 = UScalar.mk (ty := .U8) 91#8 → False› (UScalar.eq_of_val_eq rfl)
    | (rename_i h; exact absurd (congrArg UScalar.val h) (by decide))

/-- When skipping whitespace reaches a quote, a successful string scan and item push give the
value index, updated document and cursor after the closing quote. -/
theorem document_value_dispatch_string
    (self : Kernel.json.Document) (text : Slice Std.U8) (cursor depth c1 : Std.Usize)
    (hskip : Kernel.json.skip_whitespace text cursor = .ok c1)
    (hb : text.val[c1.val]? = some 34#u8)
    {s e : Std.U32} {esc : Bool} {c2 : Std.Usize} {idx : Std.U32} {self1 : Kernel.json.Document}
    (hstr : Kernel.json.string text c1 = .ok (.Ok (s, e, esc), c2))
    (hpush : Kernel.json.Document.push self (.String s e esc) = .ok (idx, self1)) :
    Kernel.json.Document.value self text cursor depth = .ok (.Ok idx, self1, c2) := by
  rw [Kernel.json.Document.value.eq_def]
  refine bind_eq_of_ok hskip (bind_eq_of_ok (by rw [slice_get_usize_eq, hb]) ?_)
  dsimp only
  split
  · exfalso; rename_i h; exact absurd (congrArg UScalar.val h) (by decide)
  · exfalso; rename_i h; exact absurd (congrArg UScalar.val h) (by decide)
  · exact bind_eq_of_ok (bind_eq_of_ok hstr (bind_eq_of_ok hpush rfl)) rfl
  all_goals
    exfalso
    first
    | exact ‹34#u8 = UScalar.mk (ty := .U8) 34#8 → False› (UScalar.eq_of_val_eq rfl)
    | (rename_i h; exact absurd (congrArg UScalar.val h) (by decide))

private theorem document_object_empty_ok
    (self self1 self2 : Kernel.json.Document) (text : Slice Std.U8)
    (cursor depth c1 c2 c3 : Std.Usize) (first len q idx : Std.U32)
    (hdep : ¬ (depth ≥ Kernel.json.MAX_DEPTH))
    (hadd : Std.Usize.wrapping_add cursor 1#usize = c1)
    (hskip : Kernel.json.skip_whitespace text c1 = .ok c2)
    (hrc : text.val[c2.val]? = some 125#u8)
    (hadd2 : Std.Usize.wrapping_add c2 1#usize = c3)
    (hdup : Kernel.json.Document.reject_duplicate_keys self text (alloc.vec.Vec.len self.stack) =
      .ok (.Ok ()))
    (hclose : Kernel.json.Document.close self (alloc.vec.Vec.len self.stack) = .ok ((first, len), self1))
    (hdiv : (len / 2#u32 : Result Std.U32) = .ok q)
    (hpush : Kernel.json.Document.push self1 (.Object first q) = .ok (idx, self2)) :
    Kernel.json.Document.object self text cursor depth = .ok (.Ok idx, self2, c3) := by
  have h125 : (some (125#u8 : Std.U8) == some 125#u8) = true := by decide
  rw [Kernel.json.Document.object.eq_def, ite_eq_right hdep]
  refine bind_eq_of_ok (by change Result.ok _ = _; rw [hadd])
    (bind_eq_of_ok hskip (bind_eq_of_ok (by rw [slice_get_usize_eq, hrc])
      (bind_eq_of_ok (by rw [option_u8_eq_some', h125]) ?_)))
  rw [ite_eq_left rfl]
  exact bind_eq_of_ok (bind_eq_of_ok (by change Result.ok _ = _; rw [hadd2]) rfl)
    (bind_eq_of_ok hdup (bind_eq_of_ok hclose (bind_eq_of_ok hdiv (bind_eq_of_ok hpush rfl))))

/-- Below the depth limit, combine a successful nonempty member loop, duplicate-key check, stack
drain, pair count and object push to obtain the object index, document and final cursor. -/
theorem document_object_nonempty_ok
    (self d self1 self2 : Kernel.json.Document) (text : Slice Std.U8)
    (cursor depth c1 c2 c3 : Std.Usize) (first len q idx : Std.U32)
    (hdep : ¬ (depth ≥ Kernel.json.MAX_DEPTH))
    (hadd : Std.Usize.wrapping_add cursor 1#usize = c1)
    (hskip : Kernel.json.skip_whitespace text c1 = .ok c2)
    (hnot125 : (text.val[c2.val]? == some 125#u8) = false)
    (hloop : Kernel.json.Document.object_loop text self c2 depth
      (alloc.vec.Vec.len self.stack) (some 125#u8) Kernel.json.MAX_DEPTH = .ok (.inr (d, c3)))
    (hdup : Kernel.json.Document.reject_duplicate_keys d text (alloc.vec.Vec.len self.stack) =
      .ok (.Ok ()))
    (hclose : Kernel.json.Document.close d (alloc.vec.Vec.len self.stack) = .ok ((first, len), self1))
    (hdiv : (len / 2#u32 : Result Std.U32) = .ok q)
    (hpush : Kernel.json.Document.push self1 (.Object first q) = .ok (idx, self2)) :
    Kernel.json.Document.object self text cursor depth = .ok (.Ok idx, self2, c3) := by
  rw [Kernel.json.Document.object.eq_def, ite_eq_right hdep]
  refine bind_eq_of_ok (by change Result.ok _ = _; rw [hadd])
    (bind_eq_of_ok hskip (bind_eq_of_ok (by rw [slice_get_usize_eq])
      (bind_eq_of_ok (by rw [option_u8_eq_some', hnot125]) ?_)))
  rw [ite_eq_right Bool.false_ne_true]
  exact bind_eq_of_ok (bind_eq_of_ok hloop rfl)
    (bind_eq_of_ok hdup (bind_eq_of_ok hclose (bind_eq_of_ok hdiv (bind_eq_of_ok hpush rfl))))

private theorem usize_add_one_eq (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val + 1 = b.val) :
    Std.Usize.wrapping_add a 1#usize = b := by
  have hb : b.val < 2 ^ 64 := by have := b.hBounds; simp [UScalarTy.numBits, w64] at this; exact this
  exact UScalar.eq_of_val_eq (by rw [usize_wrapping_add_one w64 a (by omega), h])

/-- After a successful member parse and both stack pushes, consuming a closing brace finishes the
member loop with the updated stack and the cursor past the brace. -/
theorem document_object_loop_step_close (w64 : System.Platform.numBits = 64)
    (text : Slice Std.U8) (d d1 d2 : Kernel.json.Document)
    (c0 c1 c2 c3 c4 c5 c6 c7 depth base : Std.Usize)
    (s e kIdx vIdx : Std.U32) (esc : Bool)
    (st1 st2 : alloc.vec.Vec Std.U32)
    (hskip0 : Kernel.json.skip_whitespace text c0 = .ok c1)
    (hq : text.val[c1.val]? = some 34#u8)
    (hstr : Kernel.json.string text c1 = .ok (.Ok (s, e, esc), c2))
    (hpush : Kernel.json.Document.push d (.String s e esc) = .ok (kIdx, d1))
    (hskip2 : Kernel.json.skip_whitespace text c2 = .ok c3)
    (hcol : text.val[c3.val]? = some 58#u8)
    (hadd3 : c3.val + 1 = c4.val)
    (hval : Kernel.json.Document.value d1 text c4 (Std.Usize.wrapping_add depth 1#usize) =
      .ok (.Ok vIdx, d2, c5))
    (hsp1 : alloc.vec.Vec.push d2.stack kIdx = .ok st1)
    (hsp2 : alloc.vec.Vec.push st1 vIdx = .ok st2)
    (hskip5 : Kernel.json.skip_whitespace text c5 = .ok c6)
    (hrc : text.val[c6.val]? = some 125#u8)
    (hadd6 : c6.val + 1 = c7.val) :
    Kernel.json.Document.object_loop text d c0 depth base (some 125#u8) Kernel.json.MAX_DEPTH =
      .ok (.inr ({ d2 with stack := st2 }, c7)) := by
  have h34 : (!(some (34#u8 : Std.U8) == some 34#u8)) = false := by decide
  have h58 : (!(some (58#u8 : Std.U8) == some 58#u8)) = false := by decide
  rw [Kernel.json.Document.object_loop.eq_def]
  refine bind_eq_of_ok hskip0 (bind_eq_of_ok (by rw [slice_get_usize_eq, hq])
    (bind_eq_of_ok (by rw [option_u8_ne_some, h34]) ?_))
  refine bind_eq_of_ok (x := Sum.inr (Sum.inr ({ d2 with stack := st2 }, c7))) ?_ rfl
  rw [ite_eq_right Bool.false_ne_true]
  refine bind_eq_of_ok hstr (bind_eq_of_ok hpush
    (bind_eq_of_ok hskip2 (bind_eq_of_ok (by rw [slice_get_usize_eq, hcol])
      (bind_eq_of_ok (by rw [option_u8_ne_some, h58]) ?_))))
  rw [ite_eq_right Bool.false_ne_true]
  refine bind_eq_of_ok (by change Result.ok _ = _; rw [usize_add_one_eq w64 c3 c4 hadd3])
    (bind_eq_of_ok rfl (bind_eq_of_ok hval ?_))
  refine bind_eq_of_ok (x := Sum.inr (Sum.inr ({ d2 with stack := st2 }, c7))) ?_ rfl
  refine bind_eq_of_ok hsp1 (bind_eq_of_ok hsp2
    (bind_eq_of_ok hskip5 (bind_eq_of_ok (by rw [slice_get_usize_eq, hrc]) ?_)))
  refine bind_eq_of_ok (x := Sum.inr (Sum.inr ({ d2 with stack := st2 }, c7))) ?_ rfl
  dsimp only
  split
  · exact bind_eq_of_ok (by change Result.ok _ = _; rw [usize_add_one_eq w64 c6 c7 hadd6]) rfl
  all_goals
    exfalso
    first
    | exact ‹125#u8 = UScalar.mk (ty := .U8) 125#8 → False› (UScalar.eq_of_val_eq rfl)
    | (rename_i h; exact absurd (congrArg UScalar.val h) (by decide))

/-- After a successful member parse and both stack pushes, consuming a comma reduces the loop to
the next iteration with the updated stack and unchanged depth and base. -/
theorem document_object_loop_step_comma (w64 : System.Platform.numBits = 64)
    (text : Slice Std.U8) (d d1 d2 : Kernel.json.Document)
    (c0 c1 c2 c3 c4 c5 c6 c7 depth base : Std.Usize)
    (s e kIdx vIdx : Std.U32) (esc : Bool)
    (st1 st2 : alloc.vec.Vec Std.U32)
    (hskip0 : Kernel.json.skip_whitespace text c0 = .ok c1)
    (hq : text.val[c1.val]? = some 34#u8)
    (hstr : Kernel.json.string text c1 = .ok (.Ok (s, e, esc), c2))
    (hpush : Kernel.json.Document.push d (.String s e esc) = .ok (kIdx, d1))
    (hskip2 : Kernel.json.skip_whitespace text c2 = .ok c3)
    (hcol : text.val[c3.val]? = some 58#u8)
    (hadd3 : c3.val + 1 = c4.val)
    (hval : Kernel.json.Document.value d1 text c4 (Std.Usize.wrapping_add depth 1#usize) =
      .ok (.Ok vIdx, d2, c5))
    (hsp1 : alloc.vec.Vec.push d2.stack kIdx = .ok st1)
    (hsp2 : alloc.vec.Vec.push st1 vIdx = .ok st2)
    (hskip5 : Kernel.json.skip_whitespace text c5 = .ok c6)
    (hcom : text.val[c6.val]? = some 44#u8)
    (hadd6 : c6.val + 1 = c7.val) :
    Kernel.json.Document.object_loop text d c0 depth base (some 125#u8) Kernel.json.MAX_DEPTH =
      Kernel.json.Document.object_loop text { d2 with stack := st2 } c7 depth base
        (some 125#u8) Kernel.json.MAX_DEPTH := by
  have h34 : (!(some (34#u8 : Std.U8) == some 34#u8)) = false := by decide
  have h58 : (!(some (58#u8 : Std.U8) == some 58#u8)) = false := by decide
  rw [Kernel.json.Document.object_loop.eq_def]
  refine bind_eq_of_ok hskip0 (bind_eq_of_ok (by rw [slice_get_usize_eq, hq])
    (bind_eq_of_ok (by rw [option_u8_ne_some, h34]) ?_))
  refine bind_eq_of_ok
    (x := Sum.inr (Sum.inl ({ d2 with stack := st2 }, c7, depth, base, some 125#u8, Kernel.json.MAX_DEPTH)))
    ?_ rfl
  rw [ite_eq_right Bool.false_ne_true]
  refine bind_eq_of_ok hstr (bind_eq_of_ok hpush
    (bind_eq_of_ok hskip2 (bind_eq_of_ok (by rw [slice_get_usize_eq, hcol])
      (bind_eq_of_ok (by rw [option_u8_ne_some, h58]) ?_))))
  rw [ite_eq_right Bool.false_ne_true]
  refine bind_eq_of_ok (by change Result.ok _ = _; rw [usize_add_one_eq w64 c3 c4 hadd3])
    (bind_eq_of_ok rfl (bind_eq_of_ok hval ?_))
  refine bind_eq_of_ok
    (x := Sum.inr (Sum.inl ({ d2 with stack := st2 }, c7, depth, base, some 125#u8, Kernel.json.MAX_DEPTH)))
    ?_ rfl
  refine bind_eq_of_ok hsp1 (bind_eq_of_ok hsp2
    (bind_eq_of_ok hskip5 (bind_eq_of_ok (by rw [slice_get_usize_eq, hcom]) ?_)))
  refine bind_eq_of_ok
    (x := Sum.inr (Sum.inl ({ d2 with stack := st2 }, c7, depth, base, some 125#u8, Kernel.json.MAX_DEPTH)))
    ?_ rfl
  dsimp only
  split
  · exfalso; rename_i h; exact absurd (congrArg UScalar.val h) (by decide)
  · exact bind_eq_of_ok (by change Result.ok _ = _; rw [usize_add_one_eq w64 c6 c7 hadd6]) rfl
  · exfalso; exact ‹44#u8 = UScalar.mk (ty := .U8) 44#8 → False› (UScalar.eq_of_val_eq rfl)

/-- For text shorter than `U32.max` bytes, a root value parse from empty vectors that consumes the
entire slice gives the same root and resulting document for any prior document. -/
theorem document_parse_of_value_eof (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (text : Str) (hlen : text.val.length < U32.max)
    {idx : Std.U32} {self1 : Kernel.json.Document} {c : Std.Usize}
    (hval : Kernel.json.Document.value
      { items := .new _, links := .new _, stack := .new _ } text 0#usize 0#usize =
      .ok (.Ok idx, self1, c))
    (hc : c.val = text.val.length) :
    Kernel.json.Document.parse doc text = .ok (.Ok { text, doc := self1, index := idx }, self1) := by
  have hlen32 : text.val.length < 2 ^ 32 := by have := u32_max_val; omega
  have hcast_max : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
    rw [u32_cast_usize_eq w64 core.num.U32.MAX]
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have hlt_max : ¬ (Slice.len text ≥ UScalar.cast .Usize core.num.U32.MAX) := by
    change ¬ ((UScalar.cast .Usize core.num.U32.MAX).val ≤ (Slice.len text).val)
    rw [hcast_max]; change ¬ (U32.max ≤ text.val.length); omega
  have hskip : Kernel.json.skip_whitespace text c = .ok c :=
    json_skip_whitespace_at_non_ws w64 text hlen32 c (by omega)
      (fun b hb => by rw [List.getElem?_eq_none (by omega)] at hb; cases hb)
  have hceof : c = Slice.len text := UScalar.eq_of_val_eq (by change c.val = text.val.length; exact hc)
  unfold Kernel.json.Document.parse
  simp only [alloc.vec.Vec.clear, core.str.Str.as_bytes, lift, Std.bind_ok]
  erw [Std.bind_ok]
  rw [ite_eq_right hlt_max, hval, Std.bind_ok]
  change (do
    let cursor1 ← Kernel.json.skip_whitespace text c
    if (cursor1 != Slice.len text) = true then do
      let e ← core.convert.IntoFrom.into
        Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr "trailing JSON content")
      Result.ok (core.result.Result.Err e, self1)
    else Result.ok (core.result.Result.Ok ({ text, doc := self1, index := idx } : Kernel.json.Value), self1)) = _
  rw [hskip, Std.bind_tc_ok, hceof, bne_self_eq_false, ite_eq_right Bool.false_ne_true]

/-- Reachable end-to-end control: `toStr "0"` parses through `Document.parse`, `ingest.decode`
returns `.Other v`, and both `parse.Input.record` and `parse.metadata` concretely reject it
without any assumed `NonObjectWF` hypothesis. -/
theorem control_parse_number_zero_rejected_as_record (w64 : System.Platform.numBits = 64)
    (input : Kernel.parse.Input) (doc : Kernel.json.Document) :
    ∃ v doc1 err1 err2,
      Kernel.json.Document.parse doc (toStr "0") = .ok (.Ok v, doc1) ∧
      Kernel.ingest.decode doc (toStr "0") = .ok (.Ok (.Other v), doc1) ∧
      Kernel.parse.Input.record input v = .ok (.Err err1, input) ∧
      Kernel.parse.metadata (.Other v) = .ok (.Err err2) := by
  have hutf8 : (toStr "0").val = bytesOfChars "0".toList :=
    toStr_val "0" (u32_bound_short_doc "0" (by decide))
  have hval : (toStr "0").val = [48#u8] := toStr_bytes_eq "0" (by decide) [48#u8] (by decide)
  let p : JsonNumberParts := ⟨false, [48#u8], none, none⟩
  have hv : p.Valid := by
    refine ⟨⟨by simp [p], fun b hb => ?_, fun h => by simp [p] at h⟩, ?_, ?_⟩
    · simp [p] at hb; subst hb; decide
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  obtain ⟨s, e, v, doc1, hparse, hv_eq, hitems, _, _, _, _, _, _⟩ :=
    json_document_parse_number_ok w64 doc (toStr "0") hutf8
      (by rw [hval]; have := u32_max_val; simp; omega)
      [] [] p hv (by rw [hval]; rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  have hnot_obj : ∀ first len, doc1.items.val[v.index.val]? ≠ some (.Object first len) := by
    intro first len h
    rw [hv_eq, hitems] at h; simp at h
  have hnonobj : NonObjectWF v := ⟨.Number s e, by rw [hv_eq, hitems]; rfl, fun _ _ h => by cases h⟩
  have hother := ingest_decode_other_of_non_object w64 hparse hnonobj
  obtain ⟨err1, herr1⟩ := parse_input_record_rejects_non_object_of_parse w64 input hutf8 hparse hnot_obj
  obtain ⟨err2, herr2⟩ := parse_metadata_rejects_non_object_of_parse w64 hutf8 hparse hnot_obj
  exact ⟨v, doc1, err1, err2, hparse, hother, herr1, herr2⟩

/-- Reachable end-to-end control: `toStr "[]"` parses through `Document.parse` as an empty array,
`ingest.decode` returns `.Other v`, and both `parse.Input.record` and `parse.metadata` concretely
reject it without any assumed `NonObjectWF` hypothesis. -/
theorem control_parse_empty_array_rejected (w64 : System.Platform.numBits = 64)
    (input : Kernel.parse.Input) (doc : Kernel.json.Document) :
    ∃ v doc1 err1 err2,
      Kernel.json.Document.parse doc (toStr "[]") = .ok (.Ok v, doc1) ∧
      Kernel.ingest.decode doc (toStr "[]") = .ok (.Ok (.Other v), doc1) ∧
      Kernel.parse.Input.record input v = .ok (.Err err1, input) ∧
      Kernel.parse.metadata (.Other v) = .ok (.Err err2) := by
  have hutf8 : (toStr "[]").val = bytesOfChars "[]".toList :=
    toStr_val "[]" (u32_bound_short_doc "[]" (by decide))
  have hval : (toStr "[]").val = [91#u8, 93#u8] :=
    toStr_bytes_eq "[]" (by decide) [91#u8, 93#u8] (by decide)
  have hlen : (toStr "[]").val.length < U32.max := by rw [hval]; have := u32_max_val; simp; omega
  have hlen32 : (toStr "[]").val.length < 2 ^ 32 := by have := u32_max_val; omega
  let emptyDoc : Kernel.json.Document := { items := .new _, links := .new _, stack := .new _ }
  have hskip0 : Kernel.json.skip_whitespace (toStr "[]") 0#usize = .ok 0#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "[]") hlen32 0#usize (Nat.zero_le _)
      (fun b hb => by rw [hval] at hb; simp at hb; subst hb; decide)
  have hskip1 : Kernel.json.skip_whitespace (toStr "[]") 1#usize = .ok 1#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "[]") hlen32 1#usize (by rw [hval]; decide)
      (fun b hb => by rw [hval] at hb; simp at hb; subst hb; decide)
  have hadd0_eq := usize_add_one_eq w64 0#usize 1#usize rfl
  have hadd1_eq := usize_add_one_eq w64 1#usize 2#usize rfl
  have hdep : ¬ ((0#usize : Std.Usize) ≥ Kernel.json.MAX_DEPTH) := by
    unfold Kernel.json.MAX_DEPTH; decide
  obtain ⟨first, len, self1, hclose, hci, hcl, hcs, _, _⟩ :=
    json_document_close_ok_of_lt emptyDoc (alloc.vec.Vec.len emptyDoc.stack) (Nat.le_refl _)
      (by have := u32_max_val; simp [emptyDoc, alloc.vec.Vec.new]; omega)
  obtain ⟨idx, newItems, hpush, hpi, hidx⟩ :=
    json_document_push_spec w64 self1 (.Array first len)
      (by rw [hci]; have := u32_max_val; simp [emptyDoc, alloc.vec.Vec.new]; omega)
  have hidx0 : idx = 0#u32 :=
    UScalar.eq_of_val_eq (by rw [hidx, hci]; simp [emptyDoc, alloc.vec.Vec.new])
  let doc1 : Kernel.json.Document := { self1 with items := newItems }
  have hval_ok : Kernel.json.Document.value emptyDoc (toStr "[]") 0#usize 0#usize =
      .ok (.Ok 0#u32, doc1, 2#usize) := by
    refine document_value_dispatch_array emptyDoc (toStr "[]") 0#usize 0#usize 0#usize hskip0
      (by simp [hval]) ?_
    rw [Kernel.json.Document.array.eq_def (bytes := toStr "[]"), ite_eq_right hdep]
    dsimp only [lift]
    rw [hadd0_eq, Std.bind_ok, hskip1, Std.bind_ok, str_get_usize_eq, Std.bind_ok,
      option_u8_eq_some', Std.bind_ok]
    have h1 : (toStr "[]").val[(1#usize).val]? = some 93#u8 := by simp [hval]
    rw [h1]
    simp only [beq_self_eq_true, ↓reduceIte, hadd1_eq, Std.bind_ok]
    rw [hclose, Std.bind_ok]
    change (do
      let (i, self2) ← Kernel.json.Document.push self1 (.Array first len)
      Result.ok (core.result.Result.Ok i, self2, 2#usize)) = _
    rw [hpush, Std.bind_tc_ok, hidx0]
  have hparse := document_parse_of_value_eof w64 doc (toStr "[]") hlen hval_ok
    (by rw [hval]; decide)
  let v : Kernel.json.Value := { text := toStr "[]", doc := doc1, index := 0#u32 }
  have hitems : doc1.items.val = [.Array first len] := by
    change newItems.val = [.Array first len]
    rw [hpi, hci]; simp [emptyDoc, alloc.vec.Vec.new]
  have hnot_obj : ∀ f l, doc1.items.val[v.index.val]? ≠ some (.Object f l) := by
    intro f l h; simp [v, hitems] at h
  have hnonobj : NonObjectWF v := ⟨.Array first len, by simp [v, hitems], fun _ _ h => by cases h⟩
  have hother := ingest_decode_other_of_non_object w64 hparse hnonobj
  obtain ⟨err1, herr1⟩ := parse_input_record_rejects_non_object_of_parse w64 input hutf8 hparse hnot_obj
  obtain ⟨err2, herr2⟩ := parse_metadata_rejects_non_object_of_parse w64 hutf8 hparse hnot_obj
  exact ⟨v, doc1, err1, err2, hparse, hother, herr1, herr2⟩

/-- Reachable end-to-end control: `toStr "{}"` parses through `Document.parse` as a 0-member
object, `ingest.decode` returns `.Other v`, and both `parse.Input.record` and `parse.metadata`
concretely reject it (length `0 ≠ 1`). -/
theorem control_parse_empty_object_rejected (w64 : System.Platform.numBits = 64)
    (input : Kernel.parse.Input) (doc : Kernel.json.Document) :
    ∃ v doc1 err1 err2,
      Kernel.json.Document.parse doc (toStr "{}") = .ok (.Ok v, doc1) ∧
      Kernel.ingest.decode doc (toStr "{}") = .ok (.Ok (.Other v), doc1) ∧
      Kernel.parse.Input.record input v = .ok (.Err err1, input) ∧
      Kernel.parse.metadata (.Other v) = .ok (.Err err2) := by
  have hutf8 : (toStr "{}").val = bytesOfChars "{}".toList :=
    toStr_val "{}" (u32_bound_short_doc "{}" (by decide))
  have hval : (toStr "{}").val = [123#u8, 125#u8] :=
    toStr_bytes_eq "{}" (by decide) [123#u8, 125#u8] (by decide)
  have hlen : (toStr "{}").val.length < U32.max := by rw [hval]; have := u32_max_val; simp; omega
  have hlen32 : (toStr "{}").val.length < 2 ^ 32 := by have := u32_max_val; omega
  let emptyDoc : Kernel.json.Document := { items := .new _, links := .new _, stack := .new _ }
  have hskip0 : Kernel.json.skip_whitespace (toStr "{}") 0#usize = .ok 0#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "{}") hlen32 0#usize (Nat.zero_le _)
      (fun b hb => by rw [hval] at hb; simp at hb; subst hb; decide)
  have hskip1 : Kernel.json.skip_whitespace (toStr "{}") 1#usize = .ok 1#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "{}") hlen32 1#usize (by rw [hval]; decide)
      (fun b hb => by rw [hval] at hb; simp at hb; subst hb; decide)
  have hadd0_eq := usize_add_one_eq w64 0#usize 1#usize rfl
  have hadd1_eq := usize_add_one_eq w64 1#usize 2#usize rfl
  have hdep : ¬ ((0#usize : Std.Usize) ≥ Kernel.json.MAX_DEPTH) := by
    unfold Kernel.json.MAX_DEPTH; decide
  have hdup : Kernel.json.Document.reject_duplicate_keys emptyDoc (toStr "{}")
      (alloc.vec.Vec.len emptyDoc.stack) = .ok (.Ok ()) :=
    (json_reject_duplicate_keys_spec w64 emptyDoc (toStr "{}") "{}".toList
      (alloc.vec.Vec.len emptyDoc.stack) hutf8 (Nat.le_refl _) []
      (by simp [emptyDoc, alloc.vec.Vec.new, alloc.vec.Vec.len])
      (fun _ hp => by cases hp)).1 List.nodup_nil
  obtain ⟨first, len, self1, hclose, hci, hcl, _, hfirst, hlen0⟩ :=
    json_document_close_ok_of_lt emptyDoc (alloc.vec.Vec.len emptyDoc.stack) (Nat.le_refl _)
      (by have := u32_max_val; simp [emptyDoc, alloc.vec.Vec.new]; omega)
  obtain ⟨q, hdiv, hq_val⟩ := u32_div_two_eq len
  have hq0 : q = 0#u32 := UScalar.eq_of_val_eq (by
    rw [hq_val, hlen0]; simp [emptyDoc, alloc.vec.Vec.new, alloc.vec.Vec.len])
  obtain ⟨idx, newItems, hpush, hpi, hidx⟩ :=
    json_document_push_spec w64 self1 (.Object first q)
      (by rw [hci]; have := u32_max_val; simp [emptyDoc, alloc.vec.Vec.new]; omega)
  have hidx0 : idx = 0#u32 :=
    UScalar.eq_of_val_eq (by rw [hidx, hci]; simp [emptyDoc, alloc.vec.Vec.new])
  let doc1 : Kernel.json.Document := { self1 with items := newItems }
  have hval_ok : Kernel.json.Document.value emptyDoc (toStr "{}") 0#usize 0#usize =
      .ok (.Ok 0#u32, doc1, 2#usize) := by
    refine document_value_dispatch_object emptyDoc (toStr "{}") 0#usize 0#usize 0#usize hskip0
      (by simp [hval]) ?_
    refine document_object_empty_ok emptyDoc self1 doc1 (toStr "{}")
      0#usize 0#usize 1#usize 1#usize 2#usize first len q 0#u32 hdep hadd0_eq hskip1
      (by simp [hval]) hadd1_eq hdup hclose hdiv (hidx0 ▸ hpush)
  have hparse := document_parse_of_value_eof w64 doc (toStr "{}") hlen hval_ok
    (by rw [hval]; decide)
  let v : Kernel.json.Value := { text := toStr "{}", doc := doc1, index := 0#u32 }
  have hitems : doc1.items.val = [.Object first 0#u32] := by
    change newItems.val = [.Object first 0#u32]
    rw [hpi, hci, hq0]; simp [emptyDoc, alloc.vec.Vec.new]
  have hwf_obj : ObjectMembersWF v [] :=
    ⟨first, 0#u32, by simp [v, hitems], by simp [v, doc1, hcl, hfirst], rfl, fun _ hp => by cases hp⟩
  have hother := ingest_decode_other_of_no_index_key w64 hparse hwf_obj
    (fun w h => by cases h) (fun w h => by cases h) (fun w h => by cases h)
  obtain ⟨err1, herr1⟩ := parse_input_record_rejects_len_ne_one w64 input hwf_obj (by decide)
  obtain ⟨err2, herr2⟩ := parse_metadata_rejects_len_ne_one w64 hwf_obj (by decide)
  exact ⟨v, doc1, err1, err2, hparse, hother, herr1, herr2⟩

private theorem plainChar_decide {c : Char}
    (h : c ≠ '"' ∧ c ≠ '\\' ∧ 0x20 ≤ c.toNat) : PlainChar c := by
  unfold PlainChar
  exact ⟨h.2.2, h.1, h.2.1⟩

private theorem control_strVal_parse_raw (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ (doc1 : Kernel.json.Document) (ks1 ke1 ns1 ne1 ks2 ke2 vs2 ve2 first q idx4 : Std.U32),
      Kernel.json.Document.parse doc (toStr "{\"ie\":0,\"strVal\":\"a\"}") =
        .ok (.Ok { text := toStr "{\"ie\":0,\"strVal\":\"a\"}", doc := doc1, index := idx4 }, doc1) ∧
      doc1.items.val =
        [.String ks1 ke1 false, .Number ns1 ne1, .String ks2 ke2 false,
         .String vs2 ve2 false, .Object first q] ∧
      doc1.links.val = [0#u32, 1#u32, 2#u32, 3#u32] ∧
      ks1.val = 2 ∧ ke1.val = 4 ∧ ns1.val = 6 ∧ ne1.val = 7 ∧
      ks2.val = 9 ∧ ke2.val = 15 ∧ vs2.val = 18 ∧ ve2.val = 19 ∧
      first.val = 0 ∧ q.val = 2 ∧ idx4.val = 4 := by
  let rawLine := "{\"ie\":0,\"strVal\":\"a\"}"
  let line : Slice Std.U8 := toStr rawLine
  have hutf8 : line.val = bytesOfChars rawLine.toList :=
    toStr_val rawLine (u32_bound_short_doc rawLine (by decide))
  have hval : line.val =
      [123#u8, 34#u8, 105#u8, 101#u8, 34#u8, 58#u8, 48#u8, 44#u8,
       34#u8, 115#u8, 116#u8, 114#u8, 86#u8, 97#u8, 108#u8, 34#u8, 58#u8,
       34#u8, 97#u8, 34#u8, 125#u8] :=
    toStr_bytes_eq rawLine (by decide) _ (by decide)
  have hlen : line.val.length < U32.max := by rw [hval]; have := u32_max_val; simp; omega
  have hlen32 : line.val.length < 2 ^ 32 := by have := u32_max_val; omega
  have hno_ws_all : ∀ b ∈ line.val, isJsonWs b = false := by
    rw [hval]; decide
  have hskip_at : ∀ c : Std.Usize, c.val ≤ line.val.length →
      Kernel.json.skip_whitespace line c = .ok c := by
    intro c hc
    exact json_skip_whitespace_at_non_ws w64 line hlen32 c hc
      (fun b hb => hno_ws_all b (List.mem_of_getElem? hb))
  -- Scan key 1: `"ie"` at offset 1..5
  have hrel_ie : JsonStringBodyRel ['i', 'e'] ['i', 'e'] false :=
    .plain (plainChar_decide (by decide)) (.plain (plainChar_decide (by decide)) .nil)
  obtain ⟨ks1, ke1, c_k1, hks1, hke1, hc_k1, _, _, hstr_k1⟩ :=
    json_string_of_bodyRel line 1#usize (by omega) hrel_ie
      ":0,\"strVal\":\"a\"}".toList (by rw [hutf8]; decide)
  have hc_k1_eq : c_k1 = 5#usize := UScalar.eq_of_val_eq (by
    rw [hc_k1]; change 1 + 1 + (bytesOfChars ['i', 'e']).length + 1 = 5; decide)
  -- Scan value 1: `0` at offset 6..7
  let p0 : JsonNumberParts := ⟨false, [48#u8], none, none⟩
  have hp0 : p0.Valid := by
    refine ⟨⟨by simp [p0], fun b hb => ?_, fun h => by simp [p0] at h⟩, ?_, ?_⟩
    · simp [p0] at hb; subst hb; decide
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  have hbnd0 : JsonNumberBoundary p0 ([44#u8] ++ line.val.drop 8).head? := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb; simp at hb; subst hb; decide
    · intro _ b hb; simp at hb; subst hb; decide
    · intro _ _ b hb; simp at hb; subst hb; decide
  obtain ⟨ns1, ne1, c_v1, hnum_v1, hns1, hne1, hc_v1⟩ :=
    json_number_of_parts w64 hlen 6#usize (by rw [hval]; decide) p0 hp0
      (44#u8 :: line.val.drop 8) (by simp [p0, JsonNumberParts.bytes, hval]) hbnd0
  have hc_v1_eq : c_v1 = 7#usize := UScalar.eq_of_val_eq (by rw [hc_v1]; decide)
  -- Scan key 2: `"strVal"` at offset 8..16
  have hrel_sv : JsonStringBodyRel ['s', 't', 'r', 'V', 'a', 'l'] ['s', 't', 'r', 'V', 'a', 'l'] false :=
    .plain (plainChar_decide (by decide)) (.plain (plainChar_decide (by decide))
      (.plain (plainChar_decide (by decide)) (.plain (plainChar_decide (by decide))
        (.plain (plainChar_decide (by decide)) (.plain (plainChar_decide (by decide)) .nil)))))
  obtain ⟨ks2, ke2, c_k2, hks2, hke2, hc_k2, _, _, hstr_k2⟩ :=
    json_string_of_bodyRel line 8#usize (by omega) hrel_sv
      ":\"a\"}".toList (by rw [hutf8]; decide)
  have hc_k2_eq : c_k2 = 16#usize := UScalar.eq_of_val_eq (by
    rw [hc_k2]; change 8 + 1 + (bytesOfChars ['s', 't', 'r', 'V', 'a', 'l']).length + 1 = 16; decide)
  -- Scan value 2: `"a"` at offset 17..20
  have hrel_a : JsonStringBodyRel ['a'] ['a'] false := .plain (plainChar_decide (by decide)) .nil
  obtain ⟨vs2, ve2, c_v2, hvs2, hve2, hc_v2, _, _, hstr_v2⟩ :=
    json_string_of_bodyRel line 17#usize (by omega) hrel_a
      "}".toList (by rw [hutf8]; decide)
  have hc_v2_eq : c_v2 = 20#usize := UScalar.eq_of_val_eq (by
    rw [hc_v2]; change 17 + 1 + (bytesOfChars ['a']).length + 1 = 20; decide)
  -- Step `Document.push` and `Vec.push`
  let d0 : Kernel.json.Document := { items := .new _, links := .new _, stack := .new _ }
  obtain ⟨i0, it1, hpush0, hit1, hi0⟩ := json_document_push_spec w64 d0 (.String ks1 ke1 false)
    (by have := u32_max_val; simp [d0, alloc.vec.Vec.new]; omega)
  let d1 : Kernel.json.Document := { d0 with items := it1 }
  obtain ⟨i1, it2, hval_v1_raw, hit2, hi1⟩ :=
    (json_document_value_number_dispatch w64 d1 line 6#usize
      (Std.Usize.wrapping_add 0#usize 1#usize) (hskip_at 6#usize (by rw [hval]; decide))
      (b := 48#u8) (by simp [hval]) (Or.inr (by decide))).1 ns1 ne1 c_v1 hnum_v1
      (by have := u32_max_val; simp [d1, d0, hit1, alloc.vec.Vec.new]; omega)
  let d2 : Kernel.json.Document := { d1 with items := it2 }
  have hval_v1 : Kernel.json.Document.value d1 line 6#usize (Std.Usize.wrapping_add 0#usize 1#usize) =
      .ok (.Ok i1, d2, 7#usize) := hc_v1_eq ▸ hval_v1_raw
  obtain ⟨st1, hsp1, hst1⟩ := vec_push_ok_of_lt d2.stack i0
    (by have := u32_max_val; simp [d2, d1, d0, alloc.vec.Vec.new]; omega)
  obtain ⟨st2, hsp2, hst2⟩ := vec_push_ok_of_lt st1 i1
    (by have := u32_max_val; rw [hst1]; simp [d2, d1, d0, alloc.vec.Vec.new]; omega)
  let d3 : Kernel.json.Document := { d2 with stack := st2 }
  obtain ⟨i2, it3, hpush2, hit3, hi2⟩ := json_document_push_spec w64 d3 (.String ks2 ke2 false)
    (by have := u32_max_val; simp [d3, d2, d1, d0, hit2, hit1, alloc.vec.Vec.new]; omega)
  let d4 : Kernel.json.Document := { d3 with items := it3 }
  obtain ⟨i3, it4, hpush3, hit4, hi3⟩ := json_document_push_spec w64 d4 (.String vs2 ve2 false)
    (by have := u32_max_val; simp [d4, d3, d2, d1, d0, hit3, hit2, hit1, alloc.vec.Vec.new]; omega)
  let d5 : Kernel.json.Document := { d4 with items := it4 }
  obtain ⟨st3, hsp3, hst3⟩ := vec_push_ok_of_lt d5.stack i2
    (by have := u32_max_val; rw [show d5.stack = st2 from rfl, hst2, hst1]; simp [d2, d1, d0, alloc.vec.Vec.new]; omega)
  obtain ⟨st4, hsp4, hst4⟩ := vec_push_ok_of_lt st3 i3
    (by have := u32_max_val; rw [hst3, show d5.stack = st2 from rfl, hst2, hst1]; simp [d2, d1, d0, alloc.vec.Vec.new]; omega)
  let d6 : Kernel.json.Document := { d5 with stack := st4 }
  have hi0_eq : i0 = 0#u32 := UScalar.eq_of_val_eq (by rw [hi0]; simp [d0, alloc.vec.Vec.new])
  have hi1_eq : i1 = 1#u32 := UScalar.eq_of_val_eq (by rw [hi1]; simp [d1, d0, hit1, alloc.vec.Vec.new])
  have hi2_eq : i2 = 2#u32 := UScalar.eq_of_val_eq (by rw [hi2]; simp [d3, d2, d1, d0, hit2, hit1, alloc.vec.Vec.new])
  have hi3_eq : i3 = 3#u32 := UScalar.eq_of_val_eq (by rw [hi3]; simp [d4, d3, d2, d1, d0, hit3, hit2, hit1, alloc.vec.Vec.new])
  have hd6_items : d6.items.val =
      [.String ks1 ke1 false, .Number ns1 ne1, .String ks2 ke2 false, .String vs2 ve2 false] := by
    change it4.val = _
    rw [hit4, show d4.items = it3 from rfl, hit3, show d3.items = it2 from rfl,
      hit2, show d1.items = it1 from rfl, hit1]
    simp [d0, alloc.vec.Vec.new]
  have hd6_stack : d6.stack.val = [0#u32, 1#u32, 2#u32, 3#u32] := by
    change st4.val = _
    rw [hst4, hst3, show d5.stack = st2 from rfl, hst2, hst1, hi0_eq, hi1_eq, hi2_eq, hi3_eq]
    simp [d2, d1, d0, alloc.vec.Vec.new]
  have hscan_k1 : ScannedStringAt line (.String ks1 ke1 false) ['i', 'e'] := by
    refine ⟨ks1, ke1, false, ['{', '"'], ['i', 'e'],
      "\":0,\"strVal\":\"a\"}".toList, rfl, ?_, ?_, ?_, hrel_ie⟩
    · rw [hutf8]; decide
    · rw [hks1]; decide
    · rw [hke1]; decide
  have hscan_k2 : ScannedStringAt line (.String ks2 ke2 false) ['s', 't', 'r', 'V', 'a', 'l'] := by
    refine ⟨ks2, ke2, false, "{\"ie\":0,\"".toList, ['s', 't', 'r', 'V', 'a', 'l'],
      "\":\"a\"}".toList, rfl, ?_, ?_, ?_, hrel_sv⟩
    · rw [hutf8]; decide
    · rw [hks2]; decide
    · rw [hke2]; decide
  have hdup : Kernel.json.Document.reject_duplicate_keys d6 line
      (alloc.vec.Vec.len d0.stack) = .ok (.Ok ()) := by
    have hbase0 : (alloc.vec.Vec.len d0.stack).val = 0 := by simp [d0, alloc.vec.Vec.new, alloc.vec.Vec.len]
    refine (json_reject_duplicate_keys_spec w64 d6 line rawLine.toList
      (alloc.vec.Vec.len d0.stack) hutf8 (by rw [hbase0]; exact Nat.zero_le _)
      [['i', 'e'], ['s', 't', 'r', 'V', 'a', 'l']]
      (by rw [hbase0, hd6_stack]; decide) ?_).1 (by decide)
    intro p hp
    rw [hbase0, hd6_stack, hd6_items]
    cases p with
    | zero => exact ⟨0#u32, .String ks1 ke1 false, rfl, rfl, hscan_k1⟩
    | succ p' =>
      cases p' with
      | zero => exact ⟨2#u32, .String ks2 ke2 false, rfl, rfl, hscan_k2⟩
      | succ _ => simp at hp
  obtain ⟨first, len, self1, hclose, hci, hcl, _, hfirst, hlen4⟩ :=
    json_document_close_ok_of_lt d6 (alloc.vec.Vec.len d0.stack)
      (by simp [d0, alloc.vec.Vec.new, alloc.vec.Vec.len])
      (by have := u32_max_val; rw [show d6.links = d0.links from rfl, hd6_stack]; simp [d0, alloc.vec.Vec.new]; omega)
  obtain ⟨q, hdiv, hq_val⟩ := u32_div_two_eq len
  obtain ⟨idx4, it5, hpush4, hit5, hi4⟩ :=
    json_document_push_spec w64 self1 (.Object first q)
      (by rw [hci, hd6_items]; have := u32_max_val; simp; omega)
  let doc1 : Kernel.json.Document := { self1 with items := it5 }
  have hval_v2 : Kernel.json.Document.value d4 line 17#usize (Std.Usize.wrapping_add 0#usize 1#usize) =
      .ok (.Ok i3, d5, 20#usize) :=
    document_value_dispatch_string d4 line 17#usize (Std.Usize.wrapping_add 0#usize 1#usize)
      17#usize (hskip_at 17#usize (by rw [hval]; decide)) (by simp [hval])
      (hc_v2_eq ▸ hstr_v2) hpush3
  have holoop2 : Kernel.json.Document.object_loop line d3 8#usize 0#usize
      (alloc.vec.Vec.len d0.stack) (some 125#u8) Kernel.json.MAX_DEPTH = .ok (.inr (d6, 21#usize)) :=
    document_object_loop_step_close w64 line d3 d4 d5 8#usize 8#usize 16#usize 16#usize 17#usize
      20#usize 20#usize 21#usize 0#usize (alloc.vec.Vec.len d0.stack) ks2 ke2 i2 i3 false st3 st4
      (hskip_at 8#usize (by rw [hval]; decide)) (by simp [hval]) (hc_k2_eq ▸ hstr_k2) hpush2
      (hskip_at 16#usize (by rw [hval]; decide)) (by simp [hval]) rfl hval_v2 hsp3 hsp4
      (hskip_at 20#usize (by rw [hval]; decide)) (by simp [hval]) rfl
  have holoop1 : Kernel.json.Document.object_loop line d0 1#usize 0#usize
      (alloc.vec.Vec.len d0.stack) (some 125#u8) Kernel.json.MAX_DEPTH = .ok (.inr (d6, 21#usize)) := by
    rw [document_object_loop_step_comma w64 line d0 d1 d2 1#usize 1#usize 5#usize 5#usize 6#usize
      7#usize 7#usize 8#usize 0#usize (alloc.vec.Vec.len d0.stack) ks1 ke1 i0 i1 false st1 st2
      (hskip_at 1#usize (by rw [hval]; decide)) (by simp [hval]) (hc_k1_eq ▸ hstr_k1) hpush0
      (hskip_at 5#usize (by rw [hval]; decide)) (by simp [hval]) rfl hval_v1 hsp1 hsp2
      (hskip_at 7#usize (by rw [hval]; decide)) (by simp [hval]) rfl]
    exact holoop2
  have hdep : ¬ ((0#usize : Std.Usize) ≥ Kernel.json.MAX_DEPTH) := by
    unfold Kernel.json.MAX_DEPTH; decide
  have hval_root : Kernel.json.Document.value d0 line 0#usize 0#usize =
      .ok (.Ok idx4, doc1, 21#usize) := by
    refine document_value_dispatch_object d0 line 0#usize 0#usize 0#usize
      (hskip_at 0#usize (by rw [hval]; decide)) (by simp [hval]) ?_
    refine document_object_nonempty_ok d0 d6 self1 doc1 line 0#usize 0#usize 1#usize 1#usize
      21#usize first len q idx4 hdep (usize_add_one_eq w64 0#usize 1#usize rfl)
      (hskip_at 1#usize (by rw [hval]; decide)) ?_ holoop1 hdup hclose hdiv hpush4
    rw [show line.val[(1#usize).val]? = some 34#u8 by simp [hval]]
    decide
  have hparse := document_parse_of_value_eof w64 doc line hlen hval_root
    (by rw [hval]; decide)
  have hdoc1_items : doc1.items.val =
      [.String ks1 ke1 false, .Number ns1 ne1, .String ks2 ke2 false,
       .String vs2 ve2 false, .Object first q] := by
    change it5.val = _
    rw [hit5, hci, hd6_items]; rfl
  have hdoc1_links : doc1.links.val = [0#u32, 1#u32, 2#u32, 3#u32] := by
    change self1.links.val = _
    rw [hcl, show d6.links = d0.links from rfl, hd6_stack]
    simp only [d0, alloc.vec.Vec.new, alloc.vec.Vec.len]; rfl
  have hfirst0 : first.val = 0 := by rw [hfirst]; rfl
  have hq2 : q.val = 2 := by
    rw [hq_val, hlen4, hd6_stack]; simp only [d0, alloc.vec.Vec.new, alloc.vec.Vec.len]; decide
  have hidx4_val : idx4.val = 4 := by rw [hi4, hci, hd6_items]; rfl
  exact ⟨doc1, ks1, ke1, ns1, ne1, ks2, ke2, vs2, ve2, first, q, idx4,
    hparse, hdoc1_items, hdoc1_links,
    by rw [hks1]; decide, by rw [hke1]; decide,
    by rw [hns1]; decide, by rw [hne1]; decide,
    by rw [hks2]; decide, by rw [hke2]; decide,
    by rw [hvs2]; decide, by rw [hve2]; decide,
    hfirst0, hq2, hidx4_val⟩

private theorem control_strVal_parse_step (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ (v vIe vStr : Kernel.json.Value) (doc1 : Kernel.json.Document),
      Kernel.json.Document.parse doc (toStr "{\"ie\":0,\"strVal\":\"a\"}") = .ok (.Ok v, doc1) ∧
      ObjectMembersWF v [("ie", vIe), ("strVal", vStr)] ∧
      ValueNaturalDigits vIe [48#u8] ∧
      ValueScannedString vStr ['a'] := by
  let rawLine := "{\"ie\":0,\"strVal\":\"a\"}"
  let line : Slice Std.U8 := toStr rawLine
  have hutf8 : line.val = bytesOfChars rawLine.toList :=
    toStr_val rawLine (u32_bound_short_doc rawLine (by decide))
  have hval : line.val =
      [123#u8, 34#u8, 105#u8, 101#u8, 34#u8, 58#u8, 48#u8, 44#u8,
       34#u8, 115#u8, 116#u8, 114#u8, 86#u8, 97#u8, 108#u8, 34#u8, 58#u8,
       34#u8, 97#u8, 34#u8, 125#u8] :=
    toStr_bytes_eq rawLine (by decide) _ (by decide)
  obtain ⟨doc1, ks1, ke1, ns1, ne1, ks2, ke2, vs2, ve2, first, q, idx4,
    hparse, hdoc1_items, hdoc1_links, hks1, hke1, hns1, hne1, hks2, hke2, hvs2, hve2,
    hfirst0, hq2, hidx4_val⟩ := control_strVal_parse_raw w64 doc
  obtain ⟨_, _, _, _, hwf⟩ := json_document_parse_ok_wf w64 hutf8 hparse
  let v : Kernel.json.Value := { text := line, doc := doc1, index := idx4 }
  let vIe : Kernel.json.Value := { text := line, doc := doc1, index := 1#u32 }
  let vStr : Kernel.json.Value := { text := line, doc := doc1, index := 3#u32 }
  have hrel_ie : JsonStringBodyRel ['i', 'e'] ['i', 'e'] false :=
    .plain (plainChar_decide (by decide)) (.plain (plainChar_decide (by decide)) .nil)
  have hrel_sv : JsonStringBodyRel ['s', 't', 'r', 'V', 'a', 'l'] ['s', 't', 'r', 'V', 'a', 'l'] false :=
    .plain (plainChar_decide (by decide)) (.plain (plainChar_decide (by decide))
      (.plain (plainChar_decide (by decide)) (.plain (plainChar_decide (by decide))
        (.plain (plainChar_decide (by decide)) (.plain (plainChar_decide (by decide)) .nil)))))
  have hrel_a : JsonStringBodyRel ['a'] ['a'] false := .plain (plainChar_decide (by decide)) .nil
  have hscan_k1 : ScannedStringAt line (.String ks1 ke1 false) ['i', 'e'] := by
    refine ⟨ks1, ke1, false, ['{', '"'], ['i', 'e'],
      "\":0,\"strVal\":\"a\"}".toList, rfl, ?_, ?_, ?_, hrel_ie⟩
    · rw [hutf8]; decide
    · rw [hks1]; decide
    · rw [hke1]; decide
  have hscan_k2 : ScannedStringAt line (.String ks2 ke2 false) ['s', 't', 'r', 'V', 'a', 'l'] := by
    refine ⟨ks2, ke2, false, "{\"ie\":0,\"".toList, ['s', 't', 'r', 'V', 'a', 'l'],
      "\":\"a\"}".toList, rfl, ?_, ?_, ?_, hrel_sv⟩
    · rw [hutf8]; decide
    · rw [hks2]; decide
    · rw [hke2]; decide
  have hwf_obj : ObjectMembersWF v [("ie", vIe), ("strVal", vStr)] := by
    refine ⟨first, q, ?_, ?_, by rw [hq2]; rfl, ?_⟩
    · change doc1.items.val[idx4.val]? = _; rw [hdoc1_items, hidx4_val]; rfl
    · change first.val + 2 * q.val ≤ doc1.links.val.length
      rw [hdoc1_links, hfirst0, hq2]; decide
    · intro p hp
      rw [hq2] at hp
      cases p with
      | zero =>
        exact ⟨0#u32, 1#u32, .String ks1 ke1 false, ['i', 'e'],
          by change doc1.links.val[first.val + 2 * 0]? = _; rw [hdoc1_links, hfirst0]; rfl,
          by change doc1.links.val[first.val + 2 * 0 + 1]? = _; rw [hdoc1_links, hfirst0]; rfl,
          by change doc1.items.val[(0#u32).val]? = _; rw [hdoc1_items]; rfl,
          hscan_k1,
          by change (1#u32).val < doc1.items.val.length; rw [hdoc1_items]; simp,
          rfl⟩
      | succ p' =>
        cases p' with
        | zero =>
          exact ⟨2#u32, 3#u32, .String ks2 ke2 false, ['s', 't', 'r', 'V', 'a', 'l'],
            by change doc1.links.val[first.val + 2 * 1]? = _; rw [hdoc1_links, hfirst0]; rfl,
            by change doc1.links.val[first.val + 2 * 1 + 1]? = _; rw [hdoc1_links, hfirst0]; rfl,
            by change doc1.items.val[(2#u32).val]? = _; rw [hdoc1_items]; rfl,
            hscan_k2,
            by change (3#u32).val < doc1.items.val.length; rw [hdoc1_items]; simp,
            rfl⟩
        | succ _ => omega
  have hIe_item : vIe.doc.items.val[vIe.index.val]? = some (.Number ns1 ne1) := by
    change doc1.items.val[(1#u32).val]? = _; rw [hdoc1_items]; rfl
  obtain ⟨_, _, ieRaw, _, _, _, hns_ie, _, _, hnat_ie, _⟩ :=
    documentWF_value_number w64 hwf rfl rfl hIe_item
  have hieRaw_eq : ieRaw = [48#u8] := by
    obtain ⟨s', e', heq_it, _, _, _, _, hraw_ie⟩ := hns_ie
    cases heq_it
    rw [← hraw_ie, hns1, hne1, hval]
    rfl
  obtain ⟨_, hvnd_ie, _⟩ := hnat_ie (by rw [hieRaw_eq]; intro b hb; simp at hb; subst hb; decide)
  have hStr_item : vStr.doc.items.val[vStr.index.val]? = some (.String vs2 ve2 false) := by
    change doc1.items.val[(3#u32).val]? = _; rw [hdoc1_items]; rfl
  have hscan_v2 : ValueScannedString vStr ['a'] := by
    refine ⟨.String vs2 ve2 false, hStr_item, vs2, ve2, false,
      "{\"ie\":0,\"strVal\":\"".toList, ['a'], "\"}".toList, rfl, ?_, ?_, ?_, hrel_a⟩
    · rw [hutf8]; decide
    · rw [hvs2]; decide
    · rw [hve2]; decide
  exact ⟨v, vIe, vStr, doc1, hparse, hwf_obj, hieRaw_eq ▸ hvnd_ie, hscan_v2⟩

/-- Reachable end-to-end control: `toStr "{\"ie\":0,\"strVal\":\"a\"}"` parses through
`Document.parse` (including `reject_duplicate_keys`) and decodes through `Kernel.ingest.decode`
to `.Expr (.Small 0#u64) (.Str s)` with `s.val = bytesOfChars ['a']`, with zero assumed
`ObjectMembersWF`, `ValueNaturalDigits`, or `ValueScannedString` hypotheses. -/
theorem control_parse_decode_strVal_e2e (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ (s : Str) (doc1 : Kernel.json.Document),
      Kernel.ingest.decode doc (toStr "{\"ie\":0,\"strVal\":\"a\"}") =
        .ok (.Ok (.Expr (.Small 0#u64) (.Str s)), doc1) ∧
      s.val = bytesOfChars ['a'] := by
  obtain ⟨v, vIe, vStr, doc1, hparse, hwf_obj, hvnd_ie, hscan_v2⟩ :=
    control_strVal_parse_step w64 doc
  obtain ⟨idIdx, s, hdec, _, hs_val, hsmall, _⟩ :=
    ingest_decode_strVal_ok w64 hparse hwf_obj rfl (by simp) (by simp) hvnd_ie hscan_v2
  have hnat0 : natOfDigitBytes [48#u8] = 0 := by decide
  obtain ⟨u, rfl, hu⟩ := hsmall (by rw [hnat0]; exact Nat.zero_le _)
  have hu0 : u = 0#u64 := UScalar.eq_of_val_eq (by rw [hu, hnat0]; rfl)
  exact ⟨s, doc1, hu0 ▸ hdec, hs_val⟩

end LeapRefinement.Reader
