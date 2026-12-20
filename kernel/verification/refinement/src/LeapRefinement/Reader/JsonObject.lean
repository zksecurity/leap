module

public import Kernel
public import LeapRefinement.Export.Format
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.JsonString
import all Init.Data.List.Control

/-!
# Extracted JSON Object Lookup, Exact Field Sets, Duplicate Keys, and Index Bounds

Proves record-local properties against the existing Aeneas-extracted bodies in `Kernel.Funs`
(with concrete stdlib models in `KernelModel.Std` and `KernelModel.BigUint`, introducing no new
axioms and no assumptions for opaque reader paths):

- **UTF-8 / `Cow` / `toStr` bridge**: connects `StdModel.strOfString`, `Cow0StrString.eq`,
  `Cow.eq`, and `BoxStr.from` to `bytesOfChars` and decoded `String` equality across both
  `Cow.Borrowed` and `Cow.Owned`.
- **Separation of document invariants from method guarantees**: explicitly factors out the
  well-formedness predicates that `Kernel.json.Document.parse` establishes (`ScannedStringAt`,
  `ObjectMembersWF`, `NonObjectWF`, `NumberSliceAt`, `CanonicalNatDigits`) from what the
  individual methods (`Value.get`, `Value.field`, `Document.reject_duplicate_keys`,
  `ingest.exactly`, `Value.natural_digits`, `Value.as_natural`, `ingest.index`) check locally.
- **Object lookup (`Kernel.json.Value.{is_object, len, members, get, field}`)**: exact
  characterization of key lookup on both unescaped (`Borrowed`) and escaped (`Owned`) object
  keys, plus non-object rejection (`get` returns `none`).
- **Decoded duplicate-key rejection (`Kernel.json.Document.reject_duplicate_keys`)**: exact
  equivalence with pairwise distinctness (`Nodup`) of decoded object keys, including a
  decoded-key specialization covering any two keys that decode to `"str"` (whether unescaped
  or escaped).
- **Exact field sets (`Kernel.ingest.exactly`)**: exact characterization for distinct UTF-8 key
  lists (including pigeonhole uniqueness and specialization to `["pre", "str"]`), non-object
  rejection for non-empty key lists, and an explicit boundary control on a `Null` item showing
  `exactly` with an empty key slice does not check `is_object` and accepts `len = 0` values.
- **Natural-number indices (`Kernel.json.Value.{natural_digits, as_natural}`,
  `Kernel.ingest.index`)**: exact sound and complete characterization on non-empty ASCII digit
  slices (assuming `raw ≠ []` and all bytes in `'0'..'9'`, applicable to `Name.str` (`in`,
  `pre`) and `strVal` (`ie`) index values), distinguishing `Index.Small` (`≤ U64.max`) from
  `Index.Big` (`> U64.max`, unbounded), together with controls separating `json.number` parser
  guarantees (non-emptiness, no leading zeros) from `natural_digits`/`as_natural`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Export
open Leap.Refinement.Fixpoint

/-! ### Section 1: UTF-8 `strOfString`, `toStr`, `Cow`, and `BoxStr` bridge -/

private theorem byteArray_toList_eq_data_toList (ba : ByteArray) :
    ba.toList = ba.data.toList := by
  have hsize : ba.size = ba.data.toList.length := rfl
  have hloop : ∀ (n : Nat) (acc : List UInt8),
      n ≤ ba.data.toList.length →
      ByteArray.toList.loop ba (ba.data.toList.length - n) acc =
        acc.reverse ++ ba.data.toList.drop (ba.data.toList.length - n) := by
    intro n
    induction n with
    | zero =>
      intro acc _
      unfold ByteArray.toList.loop
      have hnotlt : ¬ (ba.data.toList.length < ba.size) := by omega
      simp only [Nat.sub_zero, hnotlt, ↓reduceIte, List.drop_length, List.append_nil]
    | succ m ih =>
      intro acc hle
      unfold ByteArray.toList.loop
      have hlt_list : ba.data.toList.length - (m + 1) < ba.data.toList.length := by omega
      have hlt : ba.data.toList.length - (m + 1) < ba.size := by omega
      simp only [hlt, ↓reduceIte]
      have hstep : ba.data.toList.length - (m + 1) + 1 = ba.data.toList.length - m := by omega
      rw [hstep, ih (ba.get! (ba.data.toList.length - (m + 1)) :: acc) (by omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      have hget : ba.get! (ba.data.toList.length - (m + 1)) =
          ba.data.toList[ba.data.toList.length - (m + 1)]'hlt_list := by
        unfold ByteArray.get!
        have hlt_arr : ba.data.toList.length - (m + 1) < ba.data.size := hlt
        exact getElem!_pos ba.data (ba.data.toList.length - (m + 1)) hlt_arr
      rw [hget]
      have hdrop := List.drop_eq_getElem_cons hlt_list
      rw [hdrop, hstep]
  have h0 := hloop ba.data.toList.length [] (Nat.le_refl _)
  simpa [ByteArray.toList] using h0

private theorem list_toByteArray_data (l : List UInt8) :
    l.toByteArray.data.toList = l := by
  have hloop : ∀ (l : List UInt8) (acc : ByteArray),
      (List.toByteArray.loop l acc).data.toList = acc.data.toList ++ l := by
    intro l
    induction l with
    | nil => intro acc; simp [List.toByteArray.loop]
    | cons b bs ih =>
      intro acc
      rw [List.toByteArray.loop, ih]
      simp [ByteArray.push, List.append_assoc]
  have h0 := hloop l ByteArray.empty
  have hnil : ByteArray.empty.data.toList = [] := rfl
  rw [hnil, List.nil_append] at h0
  exact h0

private theorem toByteArray_toList_eq (l : List UInt8) : l.toByteArray.toList = l := by
  rw [byteArray_toList_eq_data_toList, list_toByteArray_data]

theorem toByteArray_ofList_map_uint8ToU8 (cs : List Char) :
    (String.ofList cs).toByteArray.toList.map uint8ToU8 = bytesOfChars cs := by
  have hba : (String.ofList cs).toByteArray = (cs.flatMap String.utf8EncodeChar).toByteArray := by
    simp [List.utf8Encode]
  rw [hba, toByteArray_toList_eq]
  rfl

private theorem u8_ofNatCore_eq_uint8ToU8 (b : UInt8) :
    U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega) =
      uint8ToU8 b := rfl

theorem strOfString_ofList (cs : List Char) (hlen : (bytesOfChars cs).length ≤ Usize.max) :
    ∃ s : Str, StdModel.strOfString (String.ofList cs) = .ok s ∧ s.val = bytesOfChars cs := by
  have hbytes :
      (String.ofList cs).toByteArray.toList.map
        (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)) =
      bytesOfChars cs := by
    simpa [u8_ofNatCore_eq_uint8ToU8] using toByteArray_ofList_map_uint8ToU8 cs
  unfold StdModel.strOfString
  dsimp only
  rw [hbytes]
  refine ⟨Slice.from (bytesOfChars cs) hlen, ?_, Slice.from_val _ hlen⟩
  simp only [hlen, ↓reduceDIte]

theorem strOfString_string (s : String) (hlen : (bytesOfChars s.toList).length ≤ Usize.max) :
    ∃ st : Str, StdModel.strOfString s = .ok st ∧ st.val = bytesOfChars s.toList := by
  have h := strOfString_ofList s.toList hlen
  rwa [String.ofList_toList] at h

theorem toStr_val (s : String) (h : s.toByteArray.size ≤ U32.max) :
    (toStr s).val = bytesOfChars s.toList := by
  have h1 : toStr s = toStrOfLe s h := by
    unfold toStr
    simp only [h, ↓reduceDIte]
  rw [h1]
  unfold toStrOfLe
  rw [Slice.from_val]
  have hmap : ∀ (l : List UInt8),
      (List.map (fun x : UInt8 =>
        U8.ofNatCore x.toNat (by have := x.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)) l) =
      List.map uint8ToU8 l := by
    intro l; rfl
  have hlist := toByteArray_ofList_map_uint8ToU8 s.toList
  rw [String.ofList_toList] at hlist
  rw [← hlist]
  apply List.map_congr_left
  intro x _
  apply UScalar.eq_of_val_eq
  rfl

theorem str_eq_iff_val_eq (a b : Str) : a = b ↔ a.val = b.val := by
  constructor
  · intro h; rw [h]
  · intro h; exact Slice.ext a b h

/-- Constructing an `Error Diagnostic` from any valid UTF-8 `toStr msg` succeeds with `.ok e`. -/
theorem error_diagnostic_from_toStr (msg : String) (h : msg.toByteArray.size ≤ U32.max) :
    ∃ e : Kernel.error_ast.Error Kernel.error.Diagnostic,
      core.convert.IntoFrom.into
        Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr msg) = .ok e := by
  have hstr : StdModel.stringOfStr (toStr msg) = .ok msg := by
    have h := stringOfStr_bytesOfChars (toStr msg) msg.toList (toStr_val msg h)
    rwa [String.ofList_toList] at h
  unfold core.convert.IntoFrom.into
    Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
    Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.from
    Kernel.error.Diagnostic.Insts.CoreConvertFromShared0Str
    Kernel.error.Diagnostic.Insts.CoreConvertFromShared0Str.from
    Str.Insts.AllocBorrowToOwnedString.to_owned
    Kernel.error.Diagnostic.Insts.CoreConvertFromString
    Kernel.error.Diagnostic.Insts.CoreConvertFromString.from
  dsimp only [core.convert.IntoFrom.into]
  rw [hstr, Std.bind_ok]
  simp only [alloc.string.String.Insts.CoreCloneClone.clone, Kernel.error.Diagnostic.new,
    Std.bind_ok]
  exact ⟨_, rfl⟩

/-- Any `Cow Str String` carrying decoded characters `out` (either `Borrowed` or `Owned`) converts
via `Cow0StrString.eq` against a UTF-8 `Str` for `kcs` to exact decoded equality. -/
theorem cow_eq_str_iff (cow : Kernel.alloc.borrow.Cow Str String)
    (out kcs : List Char) (key : Str) (hkey : key.val = bytesOfChars kcs)
    (hcow : (∃ s, cow = .Borrowed s ∧ s.val = bytesOfChars out) ∨
            (cow = .Owned (String.ofList out) ∧ (bytesOfChars out).length ≤ Usize.max)) :
    alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq cow key =
      .ok (decide (String.ofList out = String.ofList kcs)) := by
  unfold alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq
  rcases hcow with ⟨s, rfl, hs⟩ | ⟨rfl, hlen⟩
  · simp only [Std.bind_ok]
    congr 1
    exact decide_eq_decide.mpr (by
      rw [str_eq_iff_val_eq, hs, hkey]
      constructor
      · intro h; rw [bytesOfChars_inj h]
      · intro h
        have hcs : out = kcs := by
          have := congrArg String.toList h
          simpa using this
        rw [hcs])
  · obtain ⟨s, hstr, hs⟩ := strOfString_ofList out hlen
    dsimp only
    rw [hstr, Std.bind_ok]
    congr 1
    exact decide_eq_decide.mpr (by
      rw [str_eq_iff_val_eq, hs, hkey]
      constructor
      · intro h; rw [bytesOfChars_inj h]
      · intro h
        have hcs : out = kcs := by
          have := congrArg String.toList h
          simpa using this
        rw [hcs])

/-- `Cow.eq` between two `Cow Str String` values compares exact decoded strings across both
`Borrowed` and `Owned`. -/
theorem cow_eq_cow_iff (c₁ c₂ : Kernel.alloc.borrow.Cow Str String)
    (out₁ out₂ : List Char)
    (hc₁ : (∃ s, c₁ = .Borrowed s ∧ s.val = bytesOfChars out₁) ∨
           (c₁ = .Owned (String.ofList out₁) ∧ (bytesOfChars out₁).length ≤ Usize.max))
    (hc₂ : (∃ s, c₂ = .Borrowed s ∧ s.val = bytesOfChars out₂) ∨
           (c₂ = .Owned (String.ofList out₂) ∧ (bytesOfChars out₂).length ≤ Usize.max)) :
    alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq
      Kernel.Str.Insts.CoreCmpPartialEqStr
      Kernel.Str.Insts.AllocBorrowToOwnedString
      Kernel.Str.Insts.AllocBorrowToOwnedString c₁ c₂ =
      .ok (decide (String.ofList out₁ = String.ofList out₂)) := by
  have hderef : ∀ (c : Kernel.alloc.borrow.Cow Str String) (out : List Char),
      ((∃ s, c = .Borrowed s ∧ s.val = bytesOfChars out) ∨
       (c = .Owned (String.ofList out) ∧ (bytesOfChars out).length ≤ Usize.max)) →
      ∃ s : Str, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
        Kernel.Str.Insts.AllocBorrowToOwnedString c = .ok s ∧ s.val = bytesOfChars out := by
    intro c out hc
    unfold alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
    rcases hc with ⟨s, rfl, hs⟩ | ⟨rfl, hlen⟩
    · exact ⟨s, rfl, hs⟩
    · obtain ⟨s, hstr, hs⟩ := strOfString_ofList out hlen
      exact ⟨s, hstr, hs⟩
  obtain ⟨s₁, hd₁, hs₁⟩ := hderef c₁ out₁ hc₁
  obtain ⟨s₂, hd₂, hs₂⟩ := hderef c₂ out₂ hc₂
  unfold alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq
  rw [hd₁, Std.bind_ok, hd₂, Std.bind_ok]
  simp only [Str.Insts.CoreCmpPartialEqStr.eq]
  congr 1
  exact decide_eq_decide.mpr (by
    rw [str_eq_iff_val_eq, hs₁, hs₂]
    constructor
    · intro h; rw [bytesOfChars_inj h]
    · intro h
      have hcs : out₁ = out₂ := by
        have := congrArg String.toList h
        simpa using this
      rw [hcs])

/-- `BoxStr.from` on a `Cow Str String` preserves the exact UTF-8 bytes and decoded `String`. -/
theorem boxStr_from_cow (cow : Kernel.alloc.borrow.Cow Str String) (out : List Char)
    (hcow : (∃ s, cow = .Borrowed s ∧ s.val = bytesOfChars out) ∨
            (cow = .Owned (String.ofList out) ∧ (bytesOfChars out).length ≤ Usize.max)) :
    ∃ s : Str,
      BoxStr.Insts.CoreConvertFromCow0StrString.from cow = .ok s ∧
      s.val = bytesOfChars out ∧
      StdModel.stringOfStr s = .ok (String.ofList out) := by
  unfold BoxStr.Insts.CoreConvertFromCow0StrString.from
  rcases hcow with ⟨s, rfl, hs⟩ | ⟨rfl, hlen⟩
  · exact ⟨s, rfl, hs, stringOfStr_bytesOfChars s out hs⟩
  · obtain ⟨s, hstr, hs⟩ := strOfString_ofList out hlen
    exact ⟨s, hstr, hs, stringOfStr_bytesOfChars s out hs⟩

private theorem bytesOfChars_singleton_le_four (c : Char) :
    (bytesOfChars [c]).length ≤ 4 := by
  simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
  unfold String.utf8EncodeChar
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

private theorem bytesOfChars_singleton_ge_one (c : Char) :
    1 ≤ (bytesOfChars [c]).length := by
  simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
  unfold String.utf8EncodeChar
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

private theorem bytesOfChars_len_le_of_bodyRel {raw out : List Char} {esc : Bool}
    (hrel : JsonStringBodyRel raw out esc) :
    (bytesOfChars out).length ≤ (bytesOfChars raw).length := by
  induction hrel with
  | nil => simp
  | @plain c raw' out' esc' _ _ ih =>
    rw [bytesOfChars_cons c raw', bytesOfChars_cons c out', List.length_append, List.length_append]
    omega
  | @simple e c raw' out' esc' hsimp _ ih =>
    have hc : (bytesOfChars [c]).length = 1 := by
      have hc_lt : c.toNat < 0x80 := by
        unfold simpleEscapeChar? at hsimp
        split at hsimp <;> cases hsimp <;> decide
      rw [bytesOfChars_ascii hc_lt]; rfl
    have h1 : 1 ≤ (bytesOfChars ['\\']).length := bytesOfChars_singleton_ge_one '\\'
    have h2 : 1 ≤ (bytesOfChars [e]).length := bytesOfChars_singleton_ge_one e
    rw [bytesOfChars_cons '\\' (e :: raw'), bytesOfChars_cons e raw', bytesOfChars_cons c out']
    simp only [List.length_append]
    omega
  | @bmp a b c0 d va vb vc vd raw' out' esc' _ _ _ _ _ _ ih =>
    have hch_len := bytesOfChars_singleton_le_four (Char.ofNat (((va * 16 + vb) * 16 + vc) * 16 + vd))
    have h1 := bytesOfChars_singleton_ge_one '\\'
    have h2 := bytesOfChars_singleton_ge_one 'u'
    have h3 := bytesOfChars_singleton_ge_one a
    have h4 := bytesOfChars_singleton_ge_one b
    have h5 := bytesOfChars_singleton_ge_one c0
    have h6 := bytesOfChars_singleton_ge_one d
    rw [bytesOfChars_cons '\\' ('u' :: a :: b :: c0 :: d :: raw'),
      bytesOfChars_cons 'u' (a :: b :: c0 :: d :: raw'),
      bytesOfChars_cons a (b :: c0 :: d :: raw'),
      bytesOfChars_cons b (c0 :: d :: raw'),
      bytesOfChars_cons c0 (d :: raw'),
      bytesOfChars_cons d raw',
      bytesOfChars_cons (Char.ofNat _) out']
    simp only [List.length_append]
    omega
  | @surrogate a1 b1 c1 d1 a2 b2 c2 d2 v1a v1b v1c v1d v2a v2b v2c v2d raw' out' esc'
      _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hch_len := bytesOfChars_singleton_le_four
      (Char.ofNat (0x10000 + ((((v1a * 16 + v1b) * 16 + v1c) * 16 + v1d) - 0xD800) * 0x400 +
        ((((v2a * 16 + v2b) * 16 + v2c) * 16 + v2d) - 0xDC00)))
    have h1 := bytesOfChars_singleton_ge_one '\\'
    have h2 := bytesOfChars_singleton_ge_one 'u'
    have h3 := bytesOfChars_singleton_ge_one a1
    have h4 := bytesOfChars_singleton_ge_one b1
    have h5 := bytesOfChars_singleton_ge_one c1
    have h6 := bytesOfChars_singleton_ge_one d1
    have h7 := bytesOfChars_singleton_ge_one a2
    have h8 := bytesOfChars_singleton_ge_one b2
    have h9 := bytesOfChars_singleton_ge_one c2
    have h10 := bytesOfChars_singleton_ge_one d2
    rw [bytesOfChars_cons '\\' ('u' :: a1 :: b1 :: c1 :: d1 :: '\\' :: 'u' :: a2 :: b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons 'u' (a1 :: b1 :: c1 :: d1 :: '\\' :: 'u' :: a2 :: b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons a1 (b1 :: c1 :: d1 :: '\\' :: 'u' :: a2 :: b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons b1 (c1 :: d1 :: '\\' :: 'u' :: a2 :: b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons c1 (d1 :: '\\' :: 'u' :: a2 :: b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons d1 ('\\' :: 'u' :: a2 :: b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons '\\' ('u' :: a2 :: b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons 'u' (a2 :: b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons a2 (b2 :: c2 :: d2 :: raw'),
      bytesOfChars_cons b2 (c2 :: d2 :: raw'),
      bytesOfChars_cons c2 (d2 :: raw'),
      bytesOfChars_cons d2 raw',
      bytesOfChars_cons (Char.ofNat _) out']
    simp only [List.length_append]
    omega

/-! ### Section 2: Document invariants separated from local method guarantees

The predicates below explicitly state the structural invariants produced by a complete
`Kernel.json.Document.parse` run (whose full recursive parser proof is tracked separately):
- `ScannedStringAt`: an `Item.String` whose `(start, end, escaped)` span lies on UTF-8 boundaries
  in `text` and satisfies `JsonStringBodyRel`.
- `ObjectMembersWF`: a `Value` pointing to an `Item.Object first len` whose link range
  `[first, first + 2*len)` is in bounds in `doc.links`, with each key index pointing to a
  `ScannedStringAt` item in `doc.items` and each value index in bounds in `doc.items`.
- `NonObjectWF`: a `Value` pointing to an in-bounds non-`Object` item in `doc.items`.
- `NumberSliceAt` and `CanonicalNatDigits`: an `Item.Number` pointing to a byte slice in `text`,
  separating the raw slice invariant from `json.number`'s parser guarantee (non-empty ASCII digits
  with no leading zeros).
-/

/-- Document invariant for a scanned string item in `text`: `item` is `Item.String s e esc`
whose raw slice in `text` satisfies `JsonStringBodyRel` with decoded character list `out`. -/
def ScannedStringAt (text : Str) (item : Kernel.json.Item) (out : List Char) : Prop :=
  ∃ (s e : Std.U32) (esc : Bool) (pre raw suf : List Char),
    item = .String s e esc ∧
    text.val = bytesOfChars (pre ++ raw ++ suf) ∧
    s.val = (bytesOfChars pre).length ∧
    e.val = (bytesOfChars (pre ++ raw)).length ∧
    JsonStringBodyRel raw out esc

/-- Under `ScannedStringAt`, `Kernel.json.decode` succeeds with a `Cow` representing `out` whose
UTF-8 byte length fits in `Usize.max`. -/
theorem json_decode_of_scannedStringAt (w64 : System.Platform.numBits = 64)
    {text : Str} {item : Kernel.json.Item} {out : List Char}
    (hs : ScannedStringAt text item out) :
    ∃ cow : Kernel.alloc.borrow.Cow Str String,
      Kernel.json.decode text item = .ok (.Ok cow) ∧
      ((∃ sl, cow = .Borrowed sl ∧ sl.val = bytesOfChars out) ∨
       (cow = .Owned (String.ofList out) ∧ (bytesOfChars out).length ≤ Usize.max)) := by
  obtain ⟨s, e, esc, pre, raw, suf, rfl, htext, hs_eq, he_eq, hrel⟩ := hs
  obtain ⟨cow, hdec, _, hbor, hown⟩ :=
    json_decode_of_bodyRel w64 text pre raw suf htext s e hs_eq he_eq hrel
  refine ⟨cow, hdec, ?_⟩
  cases esc with
  | false =>
    obtain ⟨rawSlice, hcow, hraw_val⟩ := hbor rfl
    obtain ⟨rfl, _⟩ := (jsonStringBodyRel_unescaped_iff raw out).mp hrel
    exact Or.inl ⟨rawSlice, hcow, hraw_val⟩
  | true =>
    have hlen : (bytesOfChars out).length ≤ Usize.max := by
      have hle := bytesOfChars_len_le_of_bodyRel hrel
      have hraw_le : (bytesOfChars raw).length ≤ text.val.length := by
        rw [htext, bytesOfChars_append, bytesOfChars_append, List.length_append, List.length_append]
        omega
      have := text.property
      omega
    exact Or.inr ⟨hown rfl, hlen⟩

/-- Document invariant for an object `Value` with decoded member list `ms`:
`v.index` points to `Item.Object first len`, `first + 2*len ≤ doc.links.length`, every key link
points to a `ScannedStringAt` item decoding to `ms[p].1`, and every value link is in bounds and
equals `ms[p].2.index`. -/
def ObjectMembersWF (v : Kernel.json.Value) (ms : List (String × Kernel.json.Value)) : Prop :=
  ∃ (first len : Std.U32),
    v.doc.items.val[v.index.val]? = some (.Object first len) ∧
    first.val + 2 * len.val ≤ v.doc.links.val.length ∧
    ms.length = len.val ∧
    ∀ (p : Nat), p < len.val →
      ∃ (kIdx vIdx : Std.U32) (kItem : Kernel.json.Item) (kChars : List Char),
        v.doc.links.val[first.val + 2 * p]? = some kIdx ∧
        v.doc.links.val[first.val + 2 * p + 1]? = some vIdx ∧
        v.doc.items.val[kIdx.val]? = some kItem ∧
        ScannedStringAt v.text kItem kChars ∧
        vIdx.val < v.doc.items.val.length ∧
        ms[p]? = some (String.ofList kChars, { text := v.text, doc := v.doc, index := vIdx })

/-- Document invariant for a non-object `Value`: `v.index` is in bounds and is not `Item.Object`. -/
def NonObjectWF (v : Kernel.json.Value) : Prop :=
  ∃ item : Kernel.json.Item,
    v.doc.items.val[v.index.val]? = some item ∧
    ∀ first len, item ≠ .Object first len

/-- Document invariant for an `Item.Number s e` pointing to byte slice `raw` in `text`. -/
def NumberSliceAt (text : Str) (item : Kernel.json.Item) (raw : List Std.U8) : Prop :=
  ∃ (s e : Std.U32),
    item = .Number s e ∧
    s.val ≤ e.val ∧
    e.val ≤ text.val.length ∧
    StdModel.charBoundary text s.val = true ∧
    StdModel.charBoundary text e.val = true ∧
    (text.val.drop s.val).take (e.val - s.val) = raw

/-- Parser guarantee established by `Kernel.json.number` for nonnegative integer tokens:
non-empty ASCII digits with no leading zero when length > 1. -/
def CanonicalNatDigits (raw : List Std.U8) : Prop :=
  raw ≠ [] ∧
  (∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57) ∧
  (raw.length > 1 → raw.head? ≠ some 48#u8)

/-! ### Section 3: Extracted `Kernel.json.Value.{is_object, len, members, get, field}` -/

private theorem u32_cast_usize_val (w64 : System.Platform.numBits = 64) (x : Std.U32) :
    (UScalar.cast .Usize x).val = x.val := by
  have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  simp only [UScalar.cast_val_eq, hnum]
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  omega

private theorem vec_index_usize_eq {T : Type _} (vec : alloc.vec.Vec T) (i : Std.Usize) {x : T}
    (hx : vec.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) vec i = .ok x := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
    Slice.index_usize
  simp only [alloc.vec.Vec.val] at hx
  change (match vec.slice.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = Result.ok x
  rw [hx]

private theorem slice_index_usize_eq {T : Type _} (sl : Slice T) (i : Std.Usize) {x : T}
    (hx : sl.val[i.val]? = some x) :
    Slice.index_usize sl i = .ok x := by
  unfold Slice.index_usize
  change (match sl.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = Result.ok x
  rw [hx]

private theorem json_value_item_eq (w64 : System.Platform.numBits = 64)
    (v : Kernel.json.Value) {item : Kernel.json.Item}
    (hitem : v.doc.items.val[v.index.val]? = some item) :
    Kernel.json.Value.item v = .ok item := by
  have hcast := u32_cast_usize_val w64 v.index
  unfold Kernel.json.Value.item
  simp only [lift, Std.bind_ok]
  exact vec_index_usize_eq v.doc.items (UScalar.cast .Usize v.index) (by rw [hcast]; exact hitem)

theorem json_value_is_object_of_object (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) :
    Kernel.json.Value.is_object v = .ok true := by
  obtain ⟨first, len, hitem, _, _, _⟩ := hwf
  unfold Kernel.json.Value.is_object
  rw [json_value_item_eq w64 v hitem, Std.bind_ok]

theorem json_value_is_object_of_nonObject (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} (hwf : NonObjectWF v) :
    Kernel.json.Value.is_object v = .ok false := by
  obtain ⟨item, hitem, hne⟩ := hwf
  unfold Kernel.json.Value.is_object
  rw [json_value_item_eq w64 v hitem, Std.bind_ok]
  cases item with
  | Object first len => exact absurd rfl (hne first len)
  | Null | Bool _ | Number _ _ | String _ _ _ | Array _ _ => rfl

theorem json_value_len_of_object (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) :
    ∃ n : Std.Usize, Kernel.json.Value.len v = .ok n ∧ n.val = ms.length := by
  obtain ⟨first, len, hitem, _, hms_len, _⟩ := hwf
  refine ⟨UScalar.cast .Usize len, ?_, by rw [u32_cast_usize_val w64 len, hms_len]⟩
  unfold Kernel.json.Value.len
  rw [json_value_item_eq w64 v hitem, Std.bind_ok]

theorem json_value_len_of_item (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {item : Kernel.json.Item}
    (hitem : v.doc.items.val[v.index.val]? = some item) :
    Kernel.json.Value.len v = .ok (match item with
      | .Array _ len | .Object _ len => UScalar.cast .Usize len
      | _ => 0#usize) := by
  unfold Kernel.json.Value.len
  rw [json_value_item_eq w64 v hitem, Std.bind_ok]
  cases item <;> rfl

private theorem list_toChunksExact_two_cons {α : Type _} (a b : α) (rest : List α) :
    (List.toChunksExact 2 (by decide) (a :: b :: rest)).1 =
      [a, b] :: (List.toChunksExact 2 (by decide) rest).1 := by
  rw [List.toChunksExact]
  have hnotlt : ¬ ((a :: b :: rest).length < 2) := by simp
  simp only [hnotlt, ↓reduceDIte, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero]

private theorem list_toChunksExact_two_nil {α : Type _} :
    (List.toChunksExact 2 (by decide) ([] : List α)).1 = [] := by
  rw [List.toChunksExact]
  simp

private theorem list_map_attach_val {α : Type _} (l : List α) :
    l.attach.map (fun x => x.val) = l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (a :: ·) ih

private theorem slice_chunks_exact_two_chunks (s : Slice Std.U32) :
    ∃ ce : core.slice.iter.ChunksExact Std.U32,
      core.slice.Slice.chunks_exact s 2#usize = .ok ce ∧
      ce.chunks.map (fun c => c.val) = (List.toChunksExact 2 (by decide) s.val).1 := by
  unfold core.slice.Slice.chunks_exact
  have h2 : (2#usize).val = 2 := rfl
  have hpos : (2#usize).val > 0 := by omega
  simp only [hpos, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  simp only [List.map_map, Function.comp_def, Slice.from_val]
  rw [list_map_attach_val]
  congr 1

private theorem find_chunks_exact_nil (v : Kernel.json.Value) (rem : Slice Std.U32) (key : Str) :
    StdModel.find
      (StdModel.mapIterator (core.iter.traits.iterator.IteratorChunksExact Std.U32)
        Kernel.json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue)
      Kernel.json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool
      { iter := { chunks := [], remainder := rem }, f := v } key =
    .ok (none, { iter := { chunks := [], remainder := rem }, f := v }) := by
  rw [StdModel.find]
  simp only [StdModel.mapIterator, StdModel.mapNext,
    core.iter.traits.iterator.IteratorChunksExact,
    core.slice.iter.IteratorChunksExact.next, Std.bind_ok, uncurry]

/-- Helper: running `StdModel.find` over a list of well-formed 2-element link chunks computes
`ms.find? (fun p => p.1 == String.ofList kcs)` and returns the matching value on hit. -/
private theorem find_chunks_exact_spec (w64 : System.Platform.numBits = 64)
    (v : Kernel.json.Value) (rem : Slice Std.U32) (key : Str) (kcs : List Char)
    (hkey : key.val = bytesOfChars kcs) :
    ∀ (chunks : List (Slice Std.U32)) (ms : List (String × Kernel.json.Value)),
      chunks.length = ms.length →
      (∀ (p : Nat), p < ms.length →
        ∃ (kIdx vIdx : Std.U32) (kItem : Kernel.json.Item) (kChars : List Char),
          (chunks[p]?.map (fun c => c.val)) = some [kIdx, vIdx] ∧
          v.doc.items.val[kIdx.val]? = some kItem ∧
          ScannedStringAt v.text kItem kChars ∧
          ms[p]? = some (String.ofList kChars, { text := v.text, doc := v.doc, index := vIdx })) →
      ∃ (o : Option ((core.result.Result (Kernel.alloc.borrow.Cow Str String)
            (Kernel.error_ast.Error Kernel.error.Diagnostic)) × Kernel.json.Value))
        (it' : core.iter.adapters.map.Map (core.slice.iter.ChunksExact Std.U32)
            Kernel.json.Value.members.closure),
        StdModel.find
          (StdModel.mapIterator (core.iter.traits.iterator.IteratorChunksExact Std.U32)
            Kernel.json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue)
          Kernel.json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool
          { iter := { chunks, remainder := rem }, f := v } key = .ok (o, it') ∧
        o.map Prod.snd = (ms.find? (fun p => p.1 == String.ofList kcs)).map Prod.snd
  | [], [], _, _ => by
    refine ⟨none, _, find_chunks_exact_nil v rem key, rfl⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | chunk :: chunks', m :: ms', hlen, hall => by
    obtain ⟨kIdx, vIdx, kItem, kChars, hchunk_opt, hkItem, hscan, hm_opt⟩ := hall 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hchunk_opt hm_opt
    have hidx0 : Slice.index_usize chunk 0#usize = .ok kIdx :=
      slice_index_usize_eq chunk 0#usize (by rw [hchunk_opt]; rfl)
    have hidx1 : Slice.index_usize chunk 1#usize = .ok vIdx :=
      slice_index_usize_eq chunk 1#usize (by rw [hchunk_opt]; rfl)
    have hcast_k := u32_cast_usize_val w64 kIdx
    have hvec_k : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.json.Item)
        v.doc.items (UScalar.cast .Usize kIdx) = .ok kItem :=
      vec_index_usize_eq v.doc.items (UScalar.cast .Usize kIdx) (by rw [hcast_k]; exact hkItem)
    obtain ⟨cow, hdec, hcow⟩ := json_decode_of_scannedStringAt w64 hscan
    have hmembers_call :
        Kernel.json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue.call_mut
          v chunk = .ok ((.Ok cow, { text := v.text, doc := v.doc, index := vIdx }), v) := by
      unfold Kernel.json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue.call_mut
        Kernel.json.Value.at
      simp only [lift, hidx0, hidx1, hvec_k, hdec, Std.bind_ok]
    have heq_cow := cow_eq_str_iff cow kChars kcs key hkey hcow
    have hpred_call :
        Kernel.json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool.call_mut
          key (.Ok cow, { text := v.text, doc := v.doc, index := vIdx }) =
        .ok (decide (String.ofList kChars = String.ofList kcs), key) := by
      unfold Kernel.json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool.call_mut
        Kernel.json.Value.get.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared1Cow2StrStringBool
        Kernel.json.Value.get.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared1Cow2StrStringBool.call_once
      simp only [core.result.Result.as_ref, core.result.Result.is_ok_and, heq_cow, Std.bind_ok, uncurry]
    rw [StdModel.find]
    simp only [StdModel.mapIterator, StdModel.mapNext,
      core.iter.traits.iterator.IteratorChunksExact,
      core.slice.iter.IteratorChunksExact.next,
      Kernel.json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue,
      Kernel.json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool,
      hmembers_call, hpred_call, Std.bind_ok, uncurry]
    rw [hm_opt]
    by_cases heq : String.ofList kChars = String.ofList kcs
    · simp only [heq, decide_true, ↓reduceIte, List.find?_cons, beq_self_eq_true, Option.map_some]
      exact ⟨some (.Ok cow, { text := v.text, doc := v.doc, index := vIdx }), _, rfl, rfl⟩
    · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte, List.find?_cons,
        beq_eq_false_iff_ne.mpr heq]
      have hall' : ∀ (p : Nat), p < ms'.length →
          ∃ (kIdx vIdx : Std.U32) (kItem : Kernel.json.Item) (kChars : List Char),
            (chunks'[p]?.map (fun c => c.val)) = some [kIdx, vIdx] ∧
            v.doc.items.val[kIdx.val]? = some kItem ∧
            ScannedStringAt v.text kItem kChars ∧
            ms'[p]? = some (String.ofList kChars, { text := v.text, doc := v.doc, index := vIdx }) := by
        intro p hp
        simpa using hall (p + 1) (by simp; omega)
      exact find_chunks_exact_spec w64 v rem key kcs hkey chunks' ms' (by simp at hlen; omega) hall'

private theorem list_toChunksExact_two_getElem {α : Type _} (l : List α) (n : Nat) (hn : l.length = 2 * n) :
    (List.toChunksExact 2 (by decide) l).1.length = n ∧
    ∀ (p : Nat) (hp : p < n),
      (List.toChunksExact 2 (by decide) l).1[p]? =
        some [l[2 * p]'(by omega), l[2 * p + 1]'(by omega)] := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [list_toChunksExact_two_nil]
    | cons _ _ => simp at hn
  | succ m ih =>
    cases l with
    | nil => simp at hn
    | cons a l1 =>
    cases l1 with
    | nil => simp at hn
    | cons b rest =>
      have hrest : rest.length = 2 * m := by simp at hn; omega
      obtain ⟨hlen_r, hget_r⟩ := ih rest hrest
      rw [list_toChunksExact_two_cons]
      refine ⟨by simp [hlen_r], ?_⟩
      intro p hp
      cases p with
      | zero => simp
      | succ p' =>
        simp only [List.getElem?_cons_succ]
        rw [hget_r p' (by omega)]
        congr 1

private theorem vec_index_range_eq {T : Type _} (vec : alloc.vec.Vec T) (lo hi : Std.Usize)
    (hle : lo.val ≤ hi.val) (hbound : hi.val ≤ vec.val.length) :
    ∃ sl : Slice T,
      sl.val = (vec.val.drop lo.val).take (hi.val - lo.val) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) vec
        { start := lo, «end» := hi } = .ok sl := by
  have hle' : lo ≤ hi := hle
  have hbound' : hi.val ≤ vec.slice.length := hbound
  have hcond : lo ≤ hi ∧ hi.val ≤ vec.slice.length := ⟨hle', hbound'⟩
  have hlen_le : ((vec.val.drop lo.val).take (hi.val - lo.val)).length ≤ Usize.max := by
    have := vec.property; simp only [List.length_take, List.length_drop]; omega
  refine ⟨Slice.from ((vec.val.drop lo.val).take (hi.val - lo.val)) hlen_le, Slice.from_val _ _, ?_⟩
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index
  dsimp only
  rw [ite_eq_left hcond]
  congr 1

/-- Extracted `Kernel.json.Value.get` on a well-formed object returns the value of the first
member whose decoded key equals `String.ofList kcs`, matching both unescaped (`Borrowed`) and
escaped (`Owned`) keys. -/
theorem json_value_get_object (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (key : Str) (kcs : List Char)
    (hkey : key.val = bytesOfChars kcs) :
    Kernel.json.Value.get v key =
      .ok ((ms.find? (fun p => p.1 == String.ofList kcs)).map Prod.snd) := by
  obtain ⟨first, len, hitem, hlinks_le, hms_len, hall⟩ := hwf
  have hcast_f := u32_cast_usize_val w64 first
  have hcast_l := u32_cast_usize_val w64 len
  have hf_lt : first.val < 2 ^ 32 := by have := first.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  have hl_lt : len.val < 2 ^ 32 := by have := len.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  have humax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, w64]
  have hmul : (Std.Usize.wrapping_mul 2#usize (UScalar.cast .Usize len)).val = 2 * len.val := by
    simp only [Std.Usize.wrapping_mul, UScalar.wrapping_mul_val_eq, UScalar.size,
      UScalarTy.numBits, w64, hcast_l]
    have h2 : (2#usize).val = 2 := rfl
    rw [h2]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd : (Std.Usize.wrapping_add (UScalar.cast .Usize first)
      (Std.Usize.wrapping_mul 2#usize (UScalar.cast .Usize len))).val = first.val + 2 * len.val := by
    simp only [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size,
      UScalarTy.numBits, w64, hcast_f, hmul]
    exact Nat.mod_eq_of_lt (by omega)
  let endUsize := Std.Usize.wrapping_add (UScalar.cast .Usize first)
      (Std.Usize.wrapping_mul 2#usize (UScalar.cast .Usize len))
  obtain ⟨linksSlice, hlinks_val_raw, hlinks_idx⟩ := vec_index_range_eq v.doc.links
    (UScalar.cast .Usize first) endUsize (by rw [hcast_f, hadd]; omega) (by rw [hadd]; exact hlinks_le)
  have hlinks_val : linksSlice.val = (v.doc.links.val.drop first.val).take (2 * len.val) := by
    rw [hlinks_val_raw, hcast_f, hadd]; congr 1; omega
  let linksList := (v.doc.links.val.drop first.val).take (2 * len.val)
  have hlinks_len : linksList.length = 2 * len.val := by
    simp [linksList, List.length_take, List.length_drop]; omega
  obtain ⟨ce, hce, hce_chunks⟩ := slice_chunks_exact_two_chunks linksSlice
  rw [hlinks_val] at hce_chunks
  obtain ⟨hce_len_raw, hce_get_raw⟩ := list_toChunksExact_two_getElem linksList len.val hlinks_len
  have hce_len : ce.chunks.length = ms.length := by
    have h1 := congrArg List.length hce_chunks
    simp only [List.length_map] at h1
    change ce.chunks.length = (List.toChunksExact 2 (by decide) linksList).1.length at h1
    omega
  have hce_hall : ∀ (p : Nat), p < ms.length →
      ∃ (kIdx vIdx : Std.U32) (kItem : Kernel.json.Item) (kChars : List Char),
        (ce.chunks[p]?.map (fun c => c.val)) = some [kIdx, vIdx] ∧
        v.doc.items.val[kIdx.val]? = some kItem ∧
        ScannedStringAt v.text kItem kChars ∧
        ms[p]? = some (String.ofList kChars, { text := v.text, doc := v.doc, index := vIdx }) := by
    intro p hp
    have hp_l : p < len.val := by omega
    obtain ⟨kIdx, vIdx, kItem, kChars, hkLink, hvLink, hkItem, hscan, _, hmp⟩ := hall p hp_l
    refine ⟨kIdx, vIdx, kItem, kChars, ?_, hkItem, hscan, hmp⟩
    have hchunk_eq : (ce.chunks[p]?.map (fun c => c.val)) =
        (List.toChunksExact 2 (by decide) linksList).1[p]? := by
      have hmap := congrArg (fun l => l[p]?) hce_chunks
      simpa [List.getElem?_map] using hmap
    rw [hchunk_eq, hce_get_raw p hp_l]
    have hget_l : ∀ (off : Nat) (hoff : off < 2 * len.val),
        linksList[off]'(by omega) = v.doc.links.val[first.val + off]'(by omega) := by
      intro off hoff
      simp [linksList, List.getElem_take, List.getElem_drop]
    have h0 : linksList[2 * p]'(by omega) = kIdx := by
      rw [hget_l (2 * p) (by omega)]
      rw [List.getElem?_eq_getElem (by omega : first.val + 2 * p < v.doc.links.val.length)] at hkLink
      exact Option.some.inj hkLink
    have h1 : linksList[2 * p + 1]'(by omega) = vIdx := by
      rw [hget_l (2 * p + 1) (by omega)]
      rw [List.getElem?_eq_getElem (by omega : first.val + 2 * p + 1 < v.doc.links.val.length)] at hvLink
      exact Option.some.inj hvLink
    rw [h0, h1]
  obtain ⟨o, it', hfind, ho_snd⟩ :=
    find_chunks_exact_spec w64 v ce.remainder key kcs hkey ce.chunks ms hce_len hce_hall
  unfold Kernel.json.Value.get Kernel.json.Value.members
  rw [json_value_item_eq w64 v hitem, Std.bind_ok]
  dsimp only [lift]
  simp only [Std.bind_ok]
  rw [hlinks_idx, Std.bind_ok, hce, Std.bind_ok]
  unfold core.iter.traits.iterator.Iterator.map.default
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.find
  rw [Std.bind_ok, hfind, Std.bind_ok]
  cases o with
  | none =>
    simp only [Option.map_none] at ho_snd
    rw [← ho_snd]
    rfl
  | some p =>
    cases p with
    | mk p1 p2 =>
      simp only [Option.map_some] at ho_snd
      rw [← ho_snd]
      unfold core.option.Option.map
        Kernel.json.Value.get.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairResultCow1StrStringErrorDiagnosticValueValue
        Kernel.json.Value.get.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairResultCow1StrStringErrorDiagnosticValueValue.call_once
      dsimp only [uncurry]
      rw [Std.bind_tc_ok]

/-- Convenient corollary of `json_value_get_object` for `toStr k`. -/
theorem json_value_get_object_toStr (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (k : String) (hk : k.toByteArray.size ≤ U32.max) :
    Kernel.json.Value.get v (toStr k) =
      .ok ((ms.find? (fun p => p.1 == k)).map Prod.snd) := by
  have h := json_value_get_object w64 hwf (toStr k) k.toList (toStr_val k hk)
  rwa [String.ofList_toList] at h

/-- Extracted `Kernel.json.Value.get` returns `none` on any well-formed non-object value. -/
theorem json_value_get_non_object (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} (hwf : NonObjectWF v) (key : Str) :
    Kernel.json.Value.get v key = .ok none := by
  obtain ⟨item, hitem, hne⟩ := hwf
  let zeroEnd := Std.Usize.wrapping_add 0#usize (Std.Usize.wrapping_mul 2#usize 0#usize)
  have h0 : zeroEnd.val = 0 := by
    simp [zeroEnd, Std.Usize.wrapping_add, Std.Usize.wrapping_mul, UScalar.wrapping_add_val_eq,
      UScalar.wrapping_mul_val_eq]
  obtain ⟨emptyLinks, hempty_val, hlinks_idx⟩ :=
    vec_index_range_eq v.doc.links 0#usize zeroEnd (by rw [h0]; exact Nat.le_refl 0) (by rw [h0]; exact Nat.zero_le _)
  have hempty_nil : emptyLinks.val = [] := by
    rw [hempty_val, h0]; simp
  obtain ⟨ce, hce, hce_chunks⟩ := slice_chunks_exact_two_chunks emptyLinks
  have hce_nil : ce.chunks = [] := by
    rw [hempty_nil, list_toChunksExact_two_nil] at hce_chunks
    exact List.map_eq_nil_iff.mp hce_chunks
  unfold Kernel.json.Value.get Kernel.json.Value.members
  rw [json_value_item_eq w64 v hitem, Std.bind_ok]
  cases item with
  | Object first len => exact absurd rfl (hne first len)
  | Null | Bool _ | Number _ _ | String _ _ _ | Array _ _ =>
    dsimp only [lift]
    simp only [Std.bind_ok]
    rw [hlinks_idx, Std.bind_ok, hce, Std.bind_ok]
    unfold core.iter.traits.iterator.Iterator.map.default
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.find
    rw [Std.bind_ok]
    have hfind : StdModel.find
        (StdModel.mapIterator (core.iter.traits.iterator.IteratorChunksExact Std.U32)
          Kernel.json.Value.members.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU32PairResultCow2StrStringErrorDiagnosticValue)
        Kernel.json.Value.get.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairResultCow1StrStringErrorDiagnosticValueBool
        { iter := ce, f := v } key = .ok (none, { iter := ce, f := v }) := by
      cases ce with
      | mk chs rem =>
        simp only at hce_nil
        subst hce_nil
        exact find_chunks_exact_nil v rem key
    rw [hfind, Std.bind_ok]
    rfl

theorem json_value_field_of_get_some {v w : Kernel.json.Value} {key : Str}
    (hget : Kernel.json.Value.get v key = .ok (some w)) :
    Kernel.json.Value.field v key = .ok (.Ok w) := by
  unfold Kernel.json.Value.field
  rw [hget, Std.bind_ok]
  rfl

/-- When `Value.get v key = .ok none`, `Value.field v key` never succeeds with `.Ok`: every
terminating `Result.ok` outcome is `.Err`. -/
theorem json_value_field_of_get_none {v : Kernel.json.Value} {key : Str}
    (hget : Kernel.json.Value.get v key = .ok none) :
    ∀ r, Kernel.json.Value.field v key = .ok r → ∃ e, r = .Err e := by
  intro r hr
  unfold Kernel.json.Value.field at hr
  rw [hget, Std.bind_ok] at hr
  unfold core.option.Option.ok_or_else at hr
  obtain ⟨e, _, hr'⟩ := bind_eq_ok hr
  exact ⟨e, (Result.ok_injective hr').symm⟩

/-- Decoded-key lookup specialization: any single-member well-formed object whose sole key
decodes to `"str"` (whether scanned as raw `"str"` with `esc = false` or escaped `"\u0073tr"`
with `esc = true`) matches `Kernel.json.Value.get v (toStr "str")`. -/
theorem json_value_get_escaped_key_control (w64 : System.Platform.numBits = 64)
    (v val : Kernel.json.Value)
    (hwf : ObjectMembersWF v [("str", val)]) :
    Kernel.json.Value.get v (toStr "str") = .ok (some val) := by
  have hle : "str".toByteArray.size ≤ U32.max := by
    simp [U32.max, U32.numBits]; decide
  rw [json_value_get_object_toStr w64 hwf "str" hle]
  rfl

/-! ### Section 4: Extracted `Kernel.json.Document.reject_duplicate_keys` (decoded duplicate keys) -/

private theorem wp_spec_eq_ok {α : Type _} {m : Result α} {p : WP.Post α} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp (hm ▸ h)⟩
  | vis e k => exact absurd (hm ▸ h) (by simp [WP.spec_vis])
  | div => exact absurd (hm ▸ h) (by simp [WP.spec_div])

private theorem step_by_two_range_next
    (start stop : Std.Usize) :
    ∃ (opt : Option Std.Usize)
      (it' : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize)),
      core.iter.adapters.step_by.IteratorStepBy.next
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { iter := { start, «end» := stop }, step_by := 2#usize } = .ok (opt, it') ∧
      (start.val < stop.val →
        opt = some start ∧ it'.iter.start.val = min (start.val + 2) stop.val) ∧
      (¬ start.val < stop.val → opt = none ∧ it'.iter.start = start) ∧
      it'.iter.end = stop ∧ it'.step_by = 2#usize := by
  have hspec := core.iter.adapters.step_by.IteratorStepBy.next_Range_UScalar_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl)
    { iter := { start, «end» := stop }, step_by := 2#usize }
    (by decide : (2#usize).val > 0)
  obtain ⟨⟨opt, it'⟩, heq, hpost⟩ := wp_spec_eq_ok hspec
  refine ⟨opt, it', heq, ?_, ?_, hpost.2.1, hpost.2.2⟩
  · intro hlt
    have h := hpost.1
    rw [ite_eq_left hlt] at h
    exact h
  · intro hnotlt
    have h := hpost.1
    rw [ite_eq_right hnotlt] at h
    exact h

private theorem reject_dup_inner_loop (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (base : Std.Usize) (keys : Slice Std.U32)
    (text sMsg : Str) (i_idx : Std.Usize) (iter1 : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (ks : List (List Char))
    (hkeys_len : keys.val.length = 2 * ks.length)
    (hkeys_wf : ∀ (p : Nat) (hp : p < ks.length),
      ∃ (kIdx : Std.U32) (kItem : Kernel.json.Item),
        keys.val[2 * p]? = some kIdx ∧
        doc.items.val[kIdx.val]? = some kItem ∧
        ScannedStringAt text kItem (ks[p]'hp))
    (p : Nat) (hp : p < ks.length) (hi : i_idx.val = 2 * p) :
    ∀ (rem : Nat) (q : Nat), p < q → q + rem = ks.length → ∀ (j_idx : Std.Usize),
      j_idx.val = 2 * q →
      let iter2 : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize) :=
        { iter := { start := j_idx, «end» := Slice.len keys }, step_by := 2#usize }
      ((∀ q', q ≤ q' → (hq' : q' < ks.length) →
          String.ofList (ks[p]'hp) ≠ String.ofList (ks[q']'hq')) →
        Kernel.json.Document.reject_duplicate_keys_loop0_loop0
          iter2 doc base keys text i_idx iter1 i_idx sMsg = .ok (.inl doc)) ∧
      ((∃ q', ∃ hq' : q' < ks.length, q ≤ q' ∧
          String.ofList (ks[p]'hp) = String.ofList (ks[q']'hq')) →
        ∀ res, Kernel.json.Document.reject_duplicate_keys_loop0_loop0
          iter2 doc base keys text i_idx iter1 i_idx sMsg = .ok res →
          ∃ e, res = .inr (.inr e))
  | 0, q, hq, hrem, j_idx, hj => by
    have hge : ¬ (j_idx.val < (Slice.len keys).val) := by
      have hkl : (Slice.len keys).val = 2 * ks.length := hkeys_len
      omega
    obtain ⟨opt, it', hnext, _, hnone, _, _⟩ := step_by_two_range_next j_idx (Slice.len keys)
    obtain ⟨rfl, _⟩ := hnone hge
    constructor
    · intro _
      rw [Kernel.json.Document.reject_duplicate_keys_loop0_loop0.eq_def]
      rw [hnext, Std.bind_ok]
      simp only [uncurry]
    · rintro ⟨q', hq', hle, _⟩
      omega
  | rem' + 1, q, hq, hrem, j_idx, hj => by
    have hq_lt : q < ks.length := by omega
    have hkl : (Slice.len keys).val = 2 * ks.length := hkeys_len
    have hj_lt : j_idx.val < (Slice.len keys).val := by omega
    have hmin_eq : min (j_idx.val + 2) (Slice.len keys).val = 2 * (q + 1) := by omega
    obtain ⟨opt, it', hnext, hsome, _, hend', hstep'⟩ := step_by_two_range_next j_idx (Slice.len keys)
    obtain ⟨rfl, hstart'⟩ := hsome hj_lt
    have hit'_eq : it' = { iter := { start := it'.iter.start, «end» := Slice.len keys }, step_by := 2#usize } := by
      cases it' with
      | mk it_r sb =>
        cases it_r with
        | mk st en =>
          simp only at hend' hstep'
          subst hend' hstep'
          rfl
    obtain ⟨ki, item_i, hki_get, hitem_i, hscan_i⟩ := hkeys_wf p hp
    obtain ⟨kj, item_j, hkj_get, hitem_j, hscan_j⟩ := hkeys_wf q hq_lt
    have hkeys_i : Slice.index_usize keys i_idx = .ok ki :=
      slice_index_usize_eq keys i_idx (by rw [hi]; exact hki_get)
    have hkeys_j : Slice.index_usize keys j_idx = .ok kj :=
      slice_index_usize_eq keys j_idx (by rw [hj]; exact hkj_get)
    have hcast_i := u32_cast_usize_val w64 ki
    have hcast_j := u32_cast_usize_val w64 kj
    have hvec_i : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.json.Item)
        doc.items (UScalar.cast .Usize ki) = .ok item_i :=
      vec_index_usize_eq doc.items (UScalar.cast .Usize ki) (by rw [hcast_i]; exact hitem_i)
    have hvec_j : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.json.Item)
        doc.items (UScalar.cast .Usize kj) = .ok item_j :=
      vec_index_usize_eq doc.items (UScalar.cast .Usize kj) (by rw [hcast_j]; exact hitem_j)
    obtain ⟨c_i, hdec_i, hc_i⟩ := json_decode_of_scannedStringAt w64 hscan_i
    obtain ⟨c_j, hdec_j, hc_j⟩ := json_decode_of_scannedStringAt w64 hscan_j
    have heq_cows := cow_eq_cow_iff c_i c_j (ks[p]'hp) (ks[q]'hq_lt) hc_i hc_j
    have hih := reject_dup_inner_loop w64 doc base keys text sMsg i_idx iter1 ks hkeys_len hkeys_wf
      p hp hi rem' (q + 1) (by omega) (by omega) it'.iter.start (by rw [hstart', hmin_eq])
    constructor
    · intro hne_all
      have hne_q := hne_all q (Nat.le_refl q) hq_lt
      rw [Kernel.json.Document.reject_duplicate_keys_loop0_loop0.eq_def]
      rw [hnext, Std.bind_ok]
      dsimp only [uncurry]
      rw [hkeys_i, Std.bind_ok]
      dsimp only [lift]
      rw [Std.bind_ok, hvec_i, Std.bind_ok, hkeys_j, Std.bind_ok]
      rw [Std.bind_ok, hvec_j, Std.bind_ok, hdec_i, Std.bind_ok]
      dsimp only
      rw [hdec_j, Std.bind_ok]
      dsimp only
      rw [heq_cows, Std.bind_ok]
      rw [decide_eq_false hne_q]
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      rw [hit'_eq]
      exact hih.1 (fun q' hq'_le hq'_lt => hne_all q' (by omega) hq'_lt)
    · rintro ⟨q', hq'_lt, hq'_le, hq'_eq⟩ res hres
      rw [Kernel.json.Document.reject_duplicate_keys_loop0_loop0.eq_def] at hres
      rw [hnext, Std.bind_ok] at hres
      dsimp only [uncurry] at hres
      rw [hkeys_i, Std.bind_ok] at hres
      dsimp only [lift] at hres
      rw [Std.bind_ok, hvec_i, Std.bind_ok, hkeys_j, Std.bind_ok] at hres
      rw [Std.bind_ok, hvec_j, Std.bind_ok, hdec_i, Std.bind_ok] at hres
      dsimp only at hres
      rw [hdec_j, Std.bind_ok] at hres
      dsimp only at hres
      rw [heq_cows, Std.bind_ok] at hres
      by_cases heq : String.ofList (ks[p]'hp) = String.ofList (ks[q]'hq_lt)
      · rw [decide_eq_true heq] at hres
        simp only [↓reduceIte, Std.bind_ok] at hres
        obtain ⟨s1, hs1, hres1⟩ := bind_eq_ok hres
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨e, _, hs1⟩ := bind_eq_ok hs1
        have hs1_eq := Result.ok_injective hs1
        rw [← hs1_eq] at hres1
        simp only [Std.bind_ok] at hres1
        exact ⟨e, (Result.ok_injective hres1).symm⟩
      · rw [decide_eq_false heq] at hres
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hres
        rw [hit'_eq] at hres
        have hq'_gt : q + 1 ≤ q' := by
          by_contra hle'
          have hqq : q' = q := by omega
          subst hqq
          exact heq hq'_eq
        exact hih.2 ⟨q', hq'_lt, hq'_gt, hq'_eq⟩ res hres

private theorem reject_dup_outer_loop (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (base : Std.Usize) (keys : Slice Std.U32)
    (text sMsg : Str) (ks : List (List Char))
    (hkeys_len : keys.val.length = 2 * ks.length)
    (hkeys_wf : ∀ (p : Nat) (hp : p < ks.length),
      ∃ (kIdx : Std.U32) (kItem : Kernel.json.Item),
        keys.val[2 * p]? = some kIdx ∧
        doc.items.val[kIdx.val]? = some kItem ∧
        ScannedStringAt text kItem (ks[p]'hp)) :
    ∀ (rem : Nat) (p : Nat), p + rem = ks.length → ∀ (i_idx : Std.Usize),
      i_idx.val = 2 * p →
      let iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize) :=
        { iter := { start := i_idx, «end» := Slice.len keys }, step_by := 2#usize }
      ((∀ p' q', p ≤ p' → (hlt : p' < q') → (hq' : q' < ks.length) →
          String.ofList (ks[p']'(Nat.lt_trans hlt hq')) ≠ String.ofList (ks[q']'hq')) →
        Kernel.json.Document.reject_duplicate_keys_loop0 iter doc base keys text sMsg =
          .ok (.Ok ())) ∧
      ((∃ p' q', ∃ (hlt : p' < q') (hq' : q' < ks.length), p ≤ p' ∧
          String.ofList (ks[p']'(Nat.lt_trans hlt hq')) = String.ofList (ks[q']'hq')) →
        ∀ res, Kernel.json.Document.reject_duplicate_keys_loop0 iter doc base keys text sMsg =
          .ok res → ∃ e, res = .Err e)
  | 0, p, hrem, i_idx, hi => by
    have hge : ¬ (i_idx.val < (Slice.len keys).val) := by
      have hkl : (Slice.len keys).val = 2 * ks.length := hkeys_len
      omega
    obtain ⟨opt, it', hnext, _, hnone, _, _⟩ := step_by_two_range_next i_idx (Slice.len keys)
    obtain ⟨rfl, _⟩ := hnone hge
    constructor
    · intro _
      rw [Kernel.json.Document.reject_duplicate_keys_loop0.eq_def]
      rw [hnext, Std.bind_ok]
      simp only [uncurry]
    · rintro ⟨p', q', hlt, hq', hle, _⟩
      omega
  | rem' + 1, p, hrem, i_idx, hi => by
    have hp_lt : p < ks.length := by omega
    have hkl : (Slice.len keys).val = 2 * ks.length := hkeys_len
    have hi_lt : i_idx.val < (Slice.len keys).val := by omega
    have hmin_eq : min (i_idx.val + 2) (Slice.len keys).val = 2 * (p + 1) := by omega
    obtain ⟨opt, it', hnext, hsome, _, hend', hstep'⟩ := step_by_two_range_next i_idx (Slice.len keys)
    obtain ⟨rfl, hstart'⟩ := hsome hi_lt
    have hit'_eq : it' = { iter := { start := it'.iter.start, «end» := Slice.len keys }, step_by := 2#usize } := by
      cases it' with
      | mk it_r sb =>
        cases it_r with
        | mk st en =>
          simp only at hend' hstep'
          subst hend' hstep'
          rfl
    have hmax := keys.property
    have hadd2 : (Std.Usize.wrapping_add i_idx 2#usize).val = 2 * (p + 1) := by
      have h2 : (2#usize).val = 2 := rfl
      simp only [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size,
        UScalarTy.numBits, w64, hi, h2]
      have hbound : 2 * ks.length ≤ Usize.max := by rw [← hkeys_len]; exact hmax
      have humax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, w64]
      exact Nat.mod_eq_of_lt (by omega)
    have hstep_by_2 :
        core.iter.traits.iterator.Iterator.step_by.trait_default
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
          { start := Std.Usize.wrapping_add i_idx 2#usize, «end» := Slice.len keys } 2#usize =
        .ok { iter := { start := Std.Usize.wrapping_add i_idx 2#usize, «end» := Slice.len keys },
              step_by := 2#usize } := by
      unfold core.iter.traits.iterator.Iterator.step_by.trait_default
        core.iter.traits.iterator.Iterator.step_by.default
      have hne0 : ¬ ((2#usize).val = 0) := by decide
      rw [ite_eq_right hne0]
    have hinner := reject_dup_inner_loop w64 doc base keys text sMsg i_idx it'
      ks hkeys_len hkeys_wf p hp_lt hi rem' (p + 1) (by omega) (by omega)
      (Std.Usize.wrapping_add i_idx 2#usize) hadd2
    have hih := reject_dup_outer_loop w64 doc base keys text sMsg ks hkeys_len hkeys_wf
      rem' (p + 1) (by omega) it'.iter.start (by rw [hstart', hmin_eq])
    constructor
    · intro hnodup
      rw [Kernel.json.Document.reject_duplicate_keys_loop0.eq_def]
      rw [hnext, Std.bind_ok]
      simp only [uncurry, lift, Std.bind_ok, hstep_by_2]
      have hinner_ok := hinner.1 (fun q' hq'_le hq'_lt => hnodup p q' (Nat.le_refl p) (by omega) hq'_lt)
      rw [hinner_ok, Std.bind_ok]
      rw [hit'_eq]
      exact hih.1 (fun p' q' hp'_le hlt hq'_lt => hnodup p' q' (by omega) hlt hq'_lt)
    · rintro ⟨p', q', hlt, hq'_lt, hp'_le, heq⟩ res hres
      rw [Kernel.json.Document.reject_duplicate_keys_loop0.eq_def] at hres
      rw [hnext, Std.bind_ok] at hres
      simp only [uncurry, lift, Std.bind_ok, hstep_by_2] at hres
      by_cases hdup_p : ∃ q0, ∃ hq0 : q0 < ks.length, p + 1 ≤ q0 ∧
          String.ofList (ks[p]'hp_lt) = String.ofList (ks[q0]'hq0)
      · obtain ⟨s1, hs1, hres'⟩ := bind_eq_ok hres
        obtain ⟨e, rfl⟩ := hinner.2 hdup_p s1 hs1
        exact ⟨e, (Result.ok_injective hres').symm⟩
      · have hne_p : ∀ q0, p + 1 ≤ q0 → (hq0 : q0 < ks.length) →
            String.ofList (ks[p]'hp_lt) ≠ String.ofList (ks[q0]'hq0) := by
          intro q0 hle0 hlt0 heq0
          exact hdup_p ⟨q0, hlt0, hle0, heq0⟩
        rw [hinner.1 hne_p, Std.bind_ok] at hres
        rw [hit'_eq] at hres
        have hp'_gt : p + 1 ≤ p' := by
          by_contra hle'
          have hpp : p' = p := by omega
          subst hpp
          exact hdup_p ⟨q', hq'_lt, by omega, heq⟩
        exact hih.2 ⟨p', q', hlt, hq'_lt, hp'_gt, heq⟩ res hres

private theorem nodup_iff_pairwise_ne (l : List String) :
    l.Nodup ↔ ∀ (p q : Nat) (hlt : p < q) (hq : q < l.length), l[p]'(Nat.lt_trans hlt hq) ≠ l[q]'hq := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj p q hpq hq heq
    have := hinj (a₁ := ⟨p, Nat.lt_trans hpq hq⟩) (a₂ := ⟨q, hq⟩) heq
    have : p = q := congrArg Fin.val this
    omega
  · intro hne i j heq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with hlt | he | hgt
    · exact absurd heq (hne i.val j.val hlt j.isLt)
    · exact he
    · exact absurd heq.symm (hne j.val i.val hgt i.isLt)

/-- Extracted `Kernel.json.Document.reject_duplicate_keys` on a valid UTF-8 record slice and
well-formed even-length key/value stack slice:
- succeeds with `.ok (.Ok ())` whenever the decoded keys are pairwise distinct (`Nodup`);
- rejects every duplicate pair (including raw vs escaped collisions like `"str"` and `"\u0073tr"`):
  every terminating `.ok res` is `.Err e`, hence never `.ok (.Ok ())`. -/
theorem json_reject_duplicate_keys_spec (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (bytes : Slice Std.U8) (textCs : List Char) (base : Std.Usize)
    (hbytes : bytes.val = bytesOfChars textCs)
    (hbase : base.val ≤ doc.stack.val.length)
    (ks : List (List Char))
    (hdrop_len : (doc.stack.val.drop base.val).length = 2 * ks.length)
    (hkeys_wf : ∀ (p : Nat) (hp : p < ks.length),
      ∃ (kIdx : Std.U32) (kItem : Kernel.json.Item),
        (doc.stack.val.drop base.val)[2 * p]? = some kIdx ∧
        doc.items.val[kIdx.val]? = some kItem ∧
        ScannedStringAt bytes kItem (ks[p]'hp)) :
    ((ks.map String.ofList).Nodup →
      Kernel.json.Document.reject_duplicate_keys doc bytes base = .ok (.Ok ())) ∧
    (¬ (ks.map String.ofList).Nodup →
      ∀ res, Kernel.json.Document.reject_duplicate_keys doc bytes base = .ok res →
        ∃ e, res = .Err e) := by
  have hkeys_bound : (doc.stack.val.drop base.val).length ≤ Usize.max := by
    have := doc.stack.property; simp only [List.length_drop]; omega
  let keysSlice : Slice Std.U32 := Slice.from (doc.stack.val.drop base.val) hkeys_bound
  have hkeys_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32)
      doc.stack { start := base } = .ok keysSlice := by
    have hbase' : base.val ≤ doc.stack.slice.length := hbase
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      hbase', ↓reduceIte, Slice.drop, keysSlice, alloc.vec.Vec.val]
  let bytesStr : Str := bytes
  have hutf8 : core.str.converts.from_utf8 bytes = .ok (.Ok bytesStr) := by
    simp [core.str.converts.from_utf8, hbytes, utf8Error_bytesOfChars, bytesStr]
  have hstep_by_2 :
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := 0#usize, «end» := Slice.len keysSlice } 2#usize =
      .ok { iter := { start := 0#usize, «end» := Slice.len keysSlice }, step_by := 2#usize } := by
    unfold core.iter.traits.iterator.Iterator.step_by.trait_default
      core.iter.traits.iterator.Iterator.step_by.default
    have hne0 : ¬ ((2#usize).val = 0) := by decide
    rw [ite_eq_right hne0]
  have hkeys_val : keysSlice.val = doc.stack.val.drop base.val := Slice.from_val _ _
  have houter := reject_dup_outer_loop w64 doc base keysSlice bytesStr (toStr "records are validated UTF-8")
    ks (by rw [hkeys_val]; exact hdrop_len) (by rw [hkeys_val]; exact hkeys_wf)
    ks.length 0 (by omega) 0#usize rfl
  have hfn_eq : Kernel.json.Document.reject_duplicate_keys doc bytes base =
      Kernel.json.Document.reject_duplicate_keys_loop0
        { iter := { start := 0#usize, «end» := Slice.len keysSlice }, step_by := 2#usize }
        doc base keysSlice bytesStr (toStr "records are validated UTF-8") := by
    unfold Kernel.json.Document.reject_duplicate_keys
    rw [hkeys_idx, Std.bind_ok, hutf8, Std.bind_ok]
    simp only [core.result.Result.expect, Std.bind_ok, hstep_by_2]
  rw [hfn_eq]
  constructor
  · intro hnodup
    rw [nodup_iff_pairwise_ne] at hnodup
    apply houter.1
    intro p' q' _ hlt hq'
    have := hnodup p' q' hlt (by simp [hq'])
    simpa using this
  · intro hnot
    rw [nodup_iff_pairwise_ne] at hnot
    have hex : ∃ p' q', ∃ (hlt : p' < q') (hq' : q' < ks.length), 0 ≤ p' ∧
        String.ofList (ks[p']'(Nat.lt_trans hlt hq')) = String.ofList (ks[q']'hq') := by
      by_contra hall
      apply hnot
      intro p' q' hlt hq' heq
      simp only [List.length_map] at hq'
      simp only [List.getElem_map] at heq
      exact hall ⟨p', q', hlt, hq', Nat.zero_le _, heq⟩
    exact houter.2 hex

/-- Soundness corollary: if `Kernel.json.Document.reject_duplicate_keys` returns `.ok (.Ok ())`,
then the decoded keys are pairwise distinct (`Nodup`). -/
theorem json_reject_duplicate_keys_nodup_of_ok (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (bytes : Slice Std.U8) (textCs : List Char) (base : Std.Usize)
    (hbytes : bytes.val = bytesOfChars textCs)
    (hbase : base.val ≤ doc.stack.val.length)
    (ks : List (List Char))
    (hdrop_len : (doc.stack.val.drop base.val).length = 2 * ks.length)
    (hkeys_wf : ∀ (p : Nat) (hp : p < ks.length),
      ∃ (kIdx : Std.U32) (kItem : Kernel.json.Item),
        (doc.stack.val.drop base.val)[2 * p]? = some kIdx ∧
        doc.items.val[kIdx.val]? = some kItem ∧
        ScannedStringAt bytes kItem (ks[p]'hp))
    (hok : Kernel.json.Document.reject_duplicate_keys doc bytes base = .ok (.Ok ())) :
    (ks.map String.ofList).Nodup := by
  by_contra hnot
  obtain ⟨e, he⟩ := (json_reject_duplicate_keys_spec w64 doc bytes textCs base
    hbytes hbase ks hdrop_len hkeys_wf).2 hnot (.Ok ()) hok
  cases he

/-- Decoded duplicate-key specialization: any two-member object whose two scanned keys both
decode to `"str"` (covering any combination of raw `"str"` with `Cow.Borrowed` and escaped
`"\u0073tr"` with `Cow.Owned`) yields only `.Err` on any `.ok res` return from
`Kernel.json.Document.reject_duplicate_keys`. -/
theorem json_reject_duplicate_keys_raw_and_escaped_control (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (bytes : Slice Std.U8) (textCs : List Char) (base : Std.Usize)
    (hbytes : bytes.val = bytesOfChars textCs)
    (hbase : base.val ≤ doc.stack.val.length)
    (k0 v0 k1 v1 : Std.U32) (item0 item1 : Kernel.json.Item)
    (hdrop : doc.stack.val.drop base.val = [k0, v0, k1, v1])
    (hi0 : doc.items.val[k0.val]? = some item0)
    (hi1 : doc.items.val[k1.val]? = some item1)
    (hscan0 : ScannedStringAt bytes item0 ['s', 't', 'r'])
    (hscan1 : ScannedStringAt bytes item1 ['s', 't', 'r']) :
    ∀ res, Kernel.json.Document.reject_duplicate_keys doc bytes base = .ok res →
      ∃ e, res = .Err e := by
  have hspec := (json_reject_duplicate_keys_spec w64 doc bytes textCs base hbytes hbase
    [['s', 't', 'r'], ['s', 't', 'r']] (by rw [hdrop]; rfl) (by
      intro p hp
      have hp2 : p < 2 := hp
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · exact ⟨k0, item0, by rw [hdrop]; rfl, hi0, hscan0⟩
      · exact ⟨k1, item1, by rw [hdrop]; rfl, hi1, hscan1⟩)).2
  apply hspec
  simp [List.nodup_cons]

/-! ### Section 5: Extracted `Kernel.ingest.exactly` (exact field sets) -/

private theorem slice_iter_next_ge {T : Type _} (s : Slice T) (i : Nat) (hge : s.val.length ≤ i) :
    (core.iter.traits.iterator.IteratorSliceIter T).next { slice := s, i } =
      .ok (none, { slice := s, i }) := by
  unfold core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
  dsimp only
  have hnotlt : ¬ (i < (Slice.len s).val) := by
    have : (Slice.len s).val = s.val.length := rfl; omega
  rw [dite_eq_right hnotlt]

private theorem slice_iter_next_lt {T : Type _} (s : Slice T) (i : Nat) (hlt : i < s.val.length) :
    (core.iter.traits.iterator.IteratorSliceIter T).next { slice := s, i } =
      .ok (some (s.val[i]'hlt), { slice := s, i := i + 1 }) := by
  unfold core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
  dsimp only
  have hlt' : i < (Slice.len s).val := hlt
  rw [dite_eq_left hlt']
  rfl

private theorem stdmodel_any_slice_keys
    (v : Kernel.json.Value) (keys : Slice Str)
    (pred : Str → Bool)
    (hget : ∀ (k : Str), k ∈ keys.val →
      (pred k = true → ∃ w, Kernel.json.Value.get v k = .ok (some w)) ∧
      (pred k = false → Kernel.json.Value.get v k = .ok none)) :
    ∀ (rem : Nat) (i : Nat), i + rem = keys.val.length →
      ∃ iter' : core.slice.iter.Iter Str,
        StdModel.any (core.iter.traits.iterator.IteratorSliceIter Str)
          Kernel.ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool
          { slice := keys, i } v =
        .ok (decide (∃ k ∈ keys.val.drop i, pred k = false), iter')
  | 0, i, hrem => by
    rw [StdModel.any, slice_iter_next_ge keys i (by omega), Std.bind_ok]
    simp only [uncurry, List.drop_eq_nil_of_le (by omega : keys.val.length ≤ i),
      List.not_mem_nil, false_and, exists_false, decide_false]
    exact ⟨_, rfl⟩
  | rem' + 1, i, hrem => by
    have hilt : i < keys.val.length := by omega
    let k := keys.val[i]'hilt
    have hk_mem : k ∈ keys.val := List.getElem_mem hilt
    have hdrop : keys.val.drop i = k :: keys.val.drop (i + 1) := List.drop_eq_getElem_cons hilt
    rw [StdModel.any, slice_iter_next_lt keys i hilt, Std.bind_ok]
    dsimp only [uncurry, Kernel.ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool,
      Kernel.ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool.call_mut]
    cases hp : pred k with
    | false =>
      have hnone := (hget k hk_mem).2 hp
      rw [hnone, Std.bind_ok]
      dsimp only [uncurry, core.option.Option.is_none]
      rw [Std.bind_ok]
      dsimp only [uncurry, Option.isNone]
      rw [ite_eq_left rfl, hdrop]
      refine ⟨{ slice := keys, i := i + 1 }, ?_⟩
      have hex : ∃ x ∈ k :: keys.val.drop (i + 1), pred x = false :=
        ⟨k, List.mem_cons_self, hp⟩
      rw [decide_eq_true hex]
    | true =>
      obtain ⟨w, hsome⟩ := (hget k hk_mem).1 hp
      rw [hsome, Std.bind_ok]
      dsimp only [uncurry, core.option.Option.is_none]
      rw [Std.bind_ok]
      dsimp only [uncurry, Option.isNone]
      rw [ite_eq_right Bool.false_ne_true, hdrop]
      obtain ⟨iter', hih⟩ := stdmodel_any_slice_keys v keys pred hget rem' (i + 1) (by omega)
      refine ⟨iter', ?_⟩
      rw [hih]
      congr 2
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨x, hx, hpx⟩; exact ⟨x, List.mem_cons_of_mem k hx, hpx⟩
      · rintro ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · rw [hp] at hpx; cases hpx
        · exact ⟨x, htl, hpx⟩

private theorem perm_of_nodup_subset_eq_length {α : Type _} [DecidableEq α]
    {xs ys : List α} (hnodup : ys.Nodup) (hlen : xs.length = ys.length)
    (hsub : ∀ y ∈ ys, y ∈ xs) :
    xs.Perm ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons y ys' ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hy_not, hnodup'⟩ := hnodup
    have hy_in : y ∈ xs := hsub y (by simp)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hy_in
    have hperm_head : (l₁ ++ y :: l₂).Perm (y :: (l₁ ++ l₂)) := List.perm_middle
    have hlen' : (l₁ ++ l₂).length = ys'.length := by simp at hlen ⊢; omega
    have hsub' : ∀ z ∈ ys', z ∈ l₁ ++ l₂ := by
      intro z hz
      have hzin := hsub z (by simp [hz])
      have hne : z ≠ y := fun h => hy_not (h ▸ hz)
      simp only [List.mem_append, List.mem_cons] at hzin ⊢
      rcases hzin with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr h2
    exact hperm_head.trans (List.Perm.cons y (ih hnodup' hlen' hsub'))

/-- Extracted `Kernel.ingest.exactly` on a well-formed object `v` with UTF-8 key list `keys`:
- succeeds with `.ok (.Ok v)` iff `ms.length = keys.length` and every key in `keys` appears in `ms`;
- when `ks.Nodup`, success implies `(ms.map Prod.fst).Perm ks` (hence exact key-set equality and
  no duplicate keys in `ms` by pigeonhole);
- otherwise, every `.ok r` outcome is `.Err e` (never `.ok (.Ok _)`). -/
theorem ingest_exactly_object_spec (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms)
    (keys : Slice Str) (ks : List String)
    (hks_len : keys.val.length = ks.length)
    (hks_utf8 : ∀ (p : Nat) (hp : p < ks.length),
      (keys.val[p]'(by omega)).val = bytesOfChars (ks[p]'hp).toList) :
    ((ms.length = ks.length ∧ ∀ k ∈ ks, ∃ w, (k, w) ∈ ms) →
      Kernel.ingest.exactly v keys = .ok (.Ok v)) ∧
    ((ms.length ≠ ks.length ∨ ∃ k ∈ ks, ∀ w, (k, w) ∉ ms) →
      ∀ r, Kernel.ingest.exactly v keys = .ok r → ∃ e, r = .Err e) := by
  obtain ⟨vlen, hvlen, hvlen_val⟩ := json_value_len_of_object w64 hwf
  have hklen_val : (Slice.len keys).val = ks.length := by simp [Slice.len, hks_len]
  have hpred_get : ∀ (k : Str), k ∈ keys.val →
      ∃ kstr : String, k.val = bytesOfChars kstr.toList ∧ kstr ∈ ks := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hk
    refine ⟨ks[p]'(by omega), hks_utf8 p (by omega), List.getElem_mem (by omega)⟩
  let pred : Str → Bool := fun k =>
    match ms.find? (fun p => decide (bytesOfChars p.1.toList = k.val)) with
    | some _ => true
    | none => false
  have hpred_spec : ∀ (k : Str), k ∈ keys.val →
      (pred k = true → ∃ w, Kernel.json.Value.get v k = .ok (some w)) ∧
      (pred k = false → Kernel.json.Value.get v k = .ok none) := by
    intro k hk
    obtain ⟨kstr, hk_val, _⟩ := hpred_get k hk
    have hget := json_value_get_object w64 hwf k kstr.toList hk_val
    rw [String.ofList_toList] at hget
    have hfind_eq : ms.find? (fun p => decide (bytesOfChars p.1.toList = k.val)) =
        ms.find? (fun p => p.1 == kstr) := by
      congr 1; funext p
      rw [hk_val]
      apply decide_eq_decide.mpr
      constructor
      · intro h
        have hlist := bytesOfChars_inj h
        have := congrArg String.ofList hlist
        simpa using this
      · intro h; rw [h]
    simp only [pred, hfind_eq]
    cases hfind : ms.find? (fun p => p.1 == kstr) with
    | none =>
      rw [hfind, Option.map_none] at hget
      exact ⟨(fun h => by cases h), fun _ => hget⟩
    | some p =>
      rw [hfind, Option.map_some] at hget
      exact ⟨(fun _ => ⟨p.2, hget⟩), fun h => by cases h⟩
  have hpred_false_iff : ∀ (k : Str) (kstr : String), k.val = bytesOfChars kstr.toList →
      (pred k = false ↔ ∀ w, (kstr, w) ∉ ms) := by
    intro k kstr hk_val
    have hfind_eq : ms.find? (fun p => decide (bytesOfChars p.1.toList = k.val)) =
        ms.find? (fun p => p.1 == kstr) := by
      congr 1; funext p; rw [hk_val]
      apply decide_eq_decide.mpr
      constructor
      · intro h; have := congrArg String.ofList (bytesOfChars_inj h); simpa using this
      · intro h; rw [h]
    simp only [pred, hfind_eq]
    cases hfind : ms.find? (fun p => p.1 == kstr) with
    | none =>
      simp only [true_iff]
      intro w hmem
      have := List.find?_eq_none.mp hfind (kstr, w) hmem
      simp at this
    | some p =>
      simp only [Bool.true_eq_false, false_iff, not_forall, not_not]
      have hmem := List.mem_of_find?_eq_some hfind
      have hpeq : p.1 = kstr := by simpa using List.find?_some hfind
      cases p with
      | mk p1 p2 =>
        simp only at hpeq
        subst hpeq
        exact ⟨p2, hmem⟩
  obtain ⟨iter', hany⟩ := stdmodel_any_slice_keys v keys pred hpred_spec keys.val.length 0 (by omega)
  constructor
  · rintro ⟨hlen_eq, hall_mem⟩
    have hne_false : (vlen != Slice.len keys) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      rw [hvlen_val, hklen_val, hlen_eq]
    have hno_missing : ¬ ∃ k ∈ keys.val.drop 0, pred k = false := by
      rintro ⟨k, hk, hpf⟩
      have hk' : k ∈ keys.val := by simpa using hk
      obtain ⟨kstr, hk_val, hk_in⟩ := hpred_get k hk'
      obtain ⟨w, hw⟩ := hall_mem kstr hk_in
      exact ((hpred_false_iff k kstr hk_val).mp hpf) w hw
    unfold Kernel.ingest.exactly
    rw [hvlen, Std.bind_ok]
    dsimp only
    rw [hne_false, ite_eq_right Bool.false_ne_true]
    simp only [core.slice.Slice.iter, Std.bind_ok,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
    rw [hany, Std.bind_ok]
    dsimp only [uncurry]
    split
    · rename_i hdec
      simp only [decide_eq_true_eq] at hdec
      exact absurd hdec hno_missing
    · rfl
  · intro hbad r hr
    unfold Kernel.ingest.exactly at hr
    rw [hvlen, Std.bind_ok] at hr
    dsimp only at hr
    by_cases hlen_eq : ms.length = ks.length
    · have hne_false : (vlen != Slice.len keys) = false := by
        simp only [bne_eq_false_iff_eq]
        apply UScalar.eq_of_val_eq
        rw [hvlen_val, hklen_val, hlen_eq]
      rw [hne_false, ite_eq_right Bool.false_ne_true] at hr
      simp only [core.slice.Slice.iter, Std.bind_ok,
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] at hr
      rw [hany, Std.bind_ok] at hr
      dsimp only [uncurry] at hr
      rcases hbad with hne | ⟨kstr, hk_in, hnot_in⟩
      · exact absurd hlen_eq hne
      · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hk_in
        have hex : ∃ k ∈ keys.val.drop 0, pred k = false := by
          refine ⟨keys.val[p]'(by omega), by simp,
            (hpred_false_iff _ _ (hks_utf8 p hp)).mpr hnot_in⟩
        split at hr
        · obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨e, _, hr⟩ := bind_eq_ok hr
          exact ⟨e, (Result.ok_injective hr).symm⟩
        · rename_i hndec
          simp only [decide_eq_true_eq] at hndec
          exact absurd hex hndec
    · have hne_true : (vlen != Slice.len keys) = true := by
        simp only [bne_iff_ne]
        intro heq
        have := congrArg UScalar.val heq
        rw [hvlen_val, hklen_val] at this
        exact hlen_eq this
      rw [hne_true, ite_eq_left rfl] at hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      obtain ⟨e, _, hr⟩ := bind_eq_ok hr
      exact ⟨e, (Result.ok_injective hr).symm⟩

/-- Pigeonhole corollary: when `ks` has no duplicate keys, `Kernel.ingest.exactly v keys = .ok (.Ok v')`
on `ObjectMembersWF v ms` guarantees `v' = v`, exact key-set permutation `(ms.map Prod.fst).Perm ks`,
and `(ms.map Prod.fst).Nodup` without assuming no duplicate keys in `ms` beforehand. -/
theorem ingest_exactly_exact_key_set (w64 : System.Platform.numBits = 64)
    {v v' : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms)
    (keys : Slice Str) (ks : List String)
    (hks_nodup : ks.Nodup)
    (hks_len : keys.val.length = ks.length)
    (hks_utf8 : ∀ (p : Nat) (hp : p < ks.length),
      (keys.val[p]'(by omega)).val = bytesOfChars (ks[p]'hp).toList)
    (hok : Kernel.ingest.exactly v keys = .ok (.Ok v')) :
    v' = v ∧
    ms.length = ks.length ∧
    (ms.map Prod.fst).Perm ks ∧
    (ms.map Prod.fst).Nodup := by
  have hspec := ingest_exactly_object_spec w64 hwf keys ks hks_len hks_utf8
  have hcond : ms.length = ks.length ∧ ∀ k ∈ ks, ∃ w, (k, w) ∈ ms := by
    by_contra hnot
    have hbad : ms.length ≠ ks.length ∨ ∃ k ∈ ks, ∀ w, (k, w) ∉ ms := by
      by_cases hl : ms.length = ks.length
      · right
        by_contra hno
        apply hnot
        refine ⟨hl, fun k hk => ?_⟩
        by_contra hnone
        exact hno ⟨k, hk, fun w hw => hnone ⟨w, hw⟩⟩
      · exact Or.inl hl
    obtain ⟨e, he⟩ := hspec.2 hbad (.Ok v') hok
    cases he
  have hok_v := hspec.1 hcond
  rw [hok_v] at hok
  have hv' : v' = v := by
    have := Result.ok_injective hok
    cases this; rfl
  have hperm : (ms.map Prod.fst).Perm ks := by
    apply perm_of_nodup_subset_eq_length hks_nodup (by simp [hcond.1])
    intro k hk
    obtain ⟨w, hw⟩ := hcond.2 k hk
    exact List.mem_map.mpr ⟨(k, w), hw, rfl⟩
  exact ⟨hv', hcond.1, hperm, hperm.nodup_iff.mpr hks_nodup⟩

/-- Extracted `Kernel.ingest.exactly` rejects any non-object value whenever `keys` is non-empty. -/
theorem ingest_exactly_rejects_non_object_nonempty (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} (hwf : NonObjectWF v)
    (keys : Slice Str) (hne : keys.val ≠ []) :
    ∀ r, Kernel.ingest.exactly v keys = .ok r → ∃ e, r = .Err e := by
  have hwf' := hwf
  obtain ⟨item, hitem, _⟩ := hwf
  obtain ⟨vlen, hvlen⟩ : ∃ vlen, Kernel.json.Value.len v = .ok vlen :=
    ⟨_, json_value_len_of_item w64 hitem⟩
  intro r hr
  unfold Kernel.ingest.exactly at hr
  rw [hvlen, Std.bind_ok] at hr
  dsimp only at hr
  by_cases hne_len : (vlen != Slice.len keys) = true
  · rw [ite_eq_left hne_len] at hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨e, _, hr⟩ := bind_eq_ok hr
    exact ⟨e, (Result.ok_injective hr).symm⟩
  · rw [ite_eq_right hne_len] at hr
    have hpos : 0 < keys.val.length := by
      cases hkv : keys.val with
      | nil => exact absurd hkv hne
      | cons _ _ => simp
    have hany_true :
        StdModel.any (core.iter.traits.iterator.IteratorSliceIter Str)
          Kernel.ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool
          { slice := keys, i := 0 } v = .ok (true, { slice := keys, i := 1 }) := by
      rw [StdModel.any, slice_iter_next_lt keys 0 hpos, Std.bind_ok]
      dsimp only [uncurry, Kernel.ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool,
        Kernel.ingest.exactly.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool.call_mut]
      rw [json_value_get_non_object w64 hwf', Std.bind_ok]
      dsimp only [uncurry, core.option.Option.is_none]
      rw [Std.bind_ok]
      dsimp only [uncurry, Option.isNone]
      rfl
    simp only [core.slice.Slice.iter, Std.bind_ok,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] at hr
    rw [hany_true, Std.bind_ok] at hr
    dsimp only [uncurry] at hr
    rw [ite_eq_left rfl] at hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨e, _, hr⟩ := bind_eq_ok hr
    exact ⟨e, (Result.ok_injective hr).symm⟩

/-- Implementation boundary control (`Item.Null` witness): `Kernel.ingest.exactly` does not check
`Value.is_object`; when passed an empty key slice `&[]`, it accepts a `Null` item (which has
`len = 0`). All current call sites pass non-empty key slices, where
`ingest_exactly_rejects_non_object_nonempty` applies. -/
theorem ingest_exactly_empty_keys_accepts_non_object (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} (hnull : v.doc.items.val[v.index.val]? = some .Null) :
    Kernel.ingest.exactly v (Slice.from [] (by simp)) = .ok (.Ok v) := by
  have hvlen := json_value_len_of_item w64 hnull
  have hzero : (Slice.len (Slice.from ([] : List Str) (by simp))) = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len]
  have hnotpos : ¬ (0 < (Slice.len (Slice.from ([] : List Str) (by simp))).val) := by
    rw [hzero]; decide
  unfold Kernel.ingest.exactly
  rw [hvlen, Std.bind_ok, hzero]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, core.slice.Slice.iter, Std.bind_ok,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
  rw [StdModel.any]
  dsimp only [core.iter.traits.iterator.IteratorSliceIter,
    core.slice.iter.IteratorSliceIter.next]
  rw [dite_eq_right hnotpos]
  simp only [Std.bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte]

/-- Specialization of `ingest_exactly_object_spec` to the `Name.str` payload keys `["pre", "str"]`. -/
theorem ingest_exactly_name_str_spec (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) :
    let keys := Array.to_slice (Array.make 2#usize [toStr "pre", toStr "str"])
    ((ms.length = 2 ∧ (∃ w, ("pre", w) ∈ ms) ∧ (∃ w, ("str", w) ∈ ms)) →
      Kernel.ingest.exactly v keys = .ok (.Ok v)) ∧
    ((ms.length ≠ 2 ∨ (∀ w, ("pre", w) ∉ ms) ∨ (∀ w, ("str", w) ∉ ms)) →
      ∀ r, Kernel.ingest.exactly v keys = .ok r → ∃ e, r = .Err e) := by
  let keys := Array.to_slice (Array.make 2#usize [toStr "pre", toStr "str"])
  have hval : keys.val = [toStr "pre", toStr "str"] := by
    simp [keys, Array.to_slice, Array.make, Slice.from_val]
  have hspec := ingest_exactly_object_spec w64 hwf keys ["pre", "str"] (by rw [hval]; rfl) (by
    intro p hp
    rcases (by simp at hp; omega : p = 0 ∨ p = 1) with rfl | rfl
    · simp only [hval, List.getElem_cons_zero]
      exact toStr_val "pre" (by simp [U32.max, U32.numBits]; decide)
    · simp only [hval, List.getElem_cons_succ, List.getElem_cons_zero]
      exact toStr_val "str" (by simp [U32.max, U32.numBits]; decide))
  constructor
  · rintro ⟨hlen, hpre, hstr⟩
    apply hspec.1
    refine ⟨hlen, fun k hk => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact hpre
    · exact hstr
  · intro hbad
    apply hspec.2
    rcases hbad with hne | hpre | hstr
    · exact Or.inl hne
    · exact Or.inr ⟨"pre", by simp, hpre⟩
    · exact Or.inr ⟨"str", by simp, hstr⟩

/-! ### Section 6: Extracted `natural_digits`, `as_natural`, `ingest.index`, and index bounds -/

/-- Exact natural-number value of a list of ASCII decimal digit bytes. -/
def natOfDigitBytes (bs : List Std.U8) : Nat :=
  bs.foldl (fun acc b => acc * 10 + (b.val - 48)) 0

/-- Exact natural-number value carried by a `Kernel.ingest.Index`. -/
def indexToNat : Kernel.ingest.Index → Nat
  | .Small n => n.val
  | .Big n => n.val

theorem natOfDigitBytes_eq_foldl_chars (cs : List Char)
    (hall : ∀ c ∈ cs, '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat) :
    natOfDigitBytes (bytesOfChars cs) =
      cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0 := by
  have hgen : ∀ (cs : List Char) (acc : Nat),
      (∀ c ∈ cs, '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat) →
      (bytesOfChars cs).foldl (fun a b => a * 10 + (b.val - 48)) acc =
      cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) acc := by
    intro cs
    induction cs with
    | nil => intro acc _; rfl
    | cons c cs' ih =>
      intro acc hc
      have hc0 := hc c (by simp)
      have hc_lt : c.toNat < 0x80 := by
        have : '9'.toNat = 57 := rfl; omega
      rw [bytesOfChars_cons, bytesOfChars_ascii hc_lt, List.singleton_append,
        List.foldl_cons, List.foldl_cons]
      have hval : (U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega)).val = c.toNat := rfl
      have h48 : '0'.toNat = 48 := rfl
      rw [hval, h48, Nat.mul_comm acc 10]
      exact ih _ (fun x hx => hc x (by simp [hx]))
  exact hgen cs 0 hall

private theorem stdmodel_all_ascii_digits (s : Slice Std.U8) :
    ∀ (rem : Nat) (i : Nat), i + rem = s.val.length →
      ∃ iter' : core.slice.iter.Iter Std.U8,
        StdModel.all (core.iter.traits.iterator.IteratorSliceIter Std.U8)
          Kernel.json.Value.natural_digits.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool
          { slice := s, i } () =
        .ok (decide (∀ b ∈ s.val.drop i, 48 ≤ b.val ∧ b.val ≤ 57), iter')
  | 0, i, hrem => by
    rw [StdModel.all, slice_iter_next_ge s i (by omega), Std.bind_ok]
    simp only [uncurry, List.drop_eq_nil_of_le (by omega : s.val.length ≤ i),
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, decide_true]
    exact ⟨_, rfl⟩
  | rem' + 1, i, hrem => by
    have hilt : i < s.val.length := by omega
    let b := s.val[i]'hilt
    have hdrop : s.val.drop i = b :: s.val.drop (i + 1) := List.drop_eq_getElem_cons hilt
    rw [StdModel.all, slice_iter_next_lt s i hilt, Std.bind_ok]
    dsimp only [uncurry, Kernel.json.Value.natural_digits.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool,
      Kernel.json.Value.natural_digits.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut]
    rw [core.num.U8.is_ascii_digit, Std.bind_ok]
    by_cases hb : 48 ≤ b.val ∧ b.val ≤ 57
    · rw [decide_eq_true hb, Std.bind_ok]
      dsimp only [uncurry]
      rw [ite_eq_left rfl, hdrop]
      obtain ⟨iter', hih⟩ := stdmodel_all_ascii_digits s rem' (i + 1) (by omega)
      refine ⟨iter', ?_⟩
      rw [hih]
      congr 2
      apply decide_eq_decide.mpr
      constructor
      · intro hall x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hb
        · exact hall x htl
      · intro hall x htl; exact hall x (List.mem_cons_of_mem b htl)
    · rw [decide_eq_false hb, Std.bind_ok]
      dsimp only [uncurry]
      rw [ite_eq_right Bool.false_ne_true, hdrop]
      refine ⟨{ slice := s, i := i + 1 }, ?_⟩
      have hnot : ¬ ∀ x ∈ b :: s.val.drop (i + 1), 48 ≤ x.val ∧ x.val ≤ 57 :=
        fun hall => hb (hall b List.mem_cons_self)
      rw [decide_eq_false hnot]

private theorem str_index_range_numberSliceAt (w64 : System.Platform.numBits = 64)
    {text : Str} {s e : Std.U32} {raw : List Std.U8}
    (hns : NumberSliceAt text (.Number s e) raw) :
    ∃ sl : Str, sl.val = raw ∧
      Str.Insts.CoreOpsIndexIndex.index
        Kernel.core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr
        text { start := UScalar.cast .Usize s, «end» := UScalar.cast .Usize e } = .ok sl := by
  obtain ⟨s', e', heq, hle, hbound, hcs, hce, hslice⟩ := hns
  cases heq
  have hcs_u := u32_cast_usize_val w64 s
  have hce_u := u32_cast_usize_val w64 e
  have hraw_len : raw.length ≤ Usize.max := by
    rw [← hslice]; have := text.property
    simp only [List.length_take, List.length_drop]; omega
  refine ⟨Slice.from raw hraw_len, Slice.from_val _ _, ?_⟩
  unfold Str.Insts.CoreOpsIndexIndex.index
    Kernel.core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    StdModel.strGet
  simp only [hcs_u, hce_u, hle, hbound, hcs, hce, and_self, ↓reduceDIte, Std.bind_ok]
  congr 1
  apply Slice.ext
  rw [Slice.from_val, Slice.from_val, List.drop_take]
  exact hslice

/-- Extracted `Kernel.json.Value.natural_digits` on a well-formed `Item.Number`: returns
`.ok (.Ok sl)` with `sl.val = raw` iff every byte in `raw` is an ASCII digit (`'0'..'9'`),
and `.ok (.Err e)` otherwise. -/
theorem json_value_natural_digits_spec (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {s e : Std.U32} {raw : List Std.U8}
    (hitem : v.doc.items.val[v.index.val]? = some (.Number s e))
    (hns : NumberSliceAt v.text (.Number s e) raw) :
    ((∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57) →
      ∃ sl : Str, sl.val = raw ∧ Kernel.json.Value.natural_digits v = .ok (.Ok sl)) ∧
    ((∃ b ∈ raw, ¬ (48 ≤ b.val ∧ b.val ≤ 57)) →
      ∃ err, Kernel.json.Value.natural_digits v = .ok (.Err err)) := by
  obtain ⟨sl, hsl_val, hidx⟩ := str_index_range_numberSliceAt w64 hns
  obtain ⟨iter', hall⟩ := stdmodel_all_ascii_digits sl sl.val.length 0 (by omega)
  simp only [List.drop_zero] at hall
  have hfn : Kernel.json.Value.natural_digits v =
      if decide (∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57) = true then .ok (.Ok sl)
      else (do
        let err ← core.convert.IntoFrom.into
          Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr "expected natural number")
        Result.ok (core.result.Result.Err err)) := by
    unfold Kernel.json.Value.natural_digits
    rw [json_value_item_eq w64 v hitem, Std.bind_ok]
    simp only [lift, Std.bind_ok, hidx, core.str.Str.bytes,
      core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all, hall, hsl_val, uncurry]
  constructor
  · intro hd
    refine ⟨sl, hsl_val, ?_⟩
    rw [hfn, decide_eq_true hd, ite_eq_left rfl]
  · intro hnot
    rw [hfn]
    have hf : ¬ (∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57) := by
      rintro hall_d; obtain ⟨b, hb, hbad⟩ := hnot; exact hbad (hall_d b hb)
    simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "expected natural number"
      (by simp [U32.max, U32.numBits]; decide)
    rw [herr, Std.bind_ok]
    exact ⟨err, rfl⟩

/-- `Kernel.json.Value.natural_digits` returns `.ok (.Err e)` on any non-`Number` item. -/
theorem json_value_natural_digits_non_number (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {item : Kernel.json.Item}
    (hitem : v.doc.items.val[v.index.val]? = some item)
    (hne : ∀ s e, item ≠ .Number s e) :
    ∃ err, Kernel.json.Value.natural_digits v = .ok (.Err err) := by
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "expected natural number"
    (by simp [U32.max, U32.numBits]; decide)
  unfold Kernel.json.Value.natural_digits
  rw [json_value_item_eq w64 v hitem, Std.bind_ok]
  cases item with
  | Number s e => exact absurd rfl (hne s e)
  | Null | Bool _ | String _ _ _ | Array _ _ | Object _ _ =>
    rw [herr, Std.bind_ok]
    exact ⟨err, rfl⟩

private theorem stdmodel_digit_ascii (b : Std.U8) (hb : 48 ≤ b.val ∧ b.val ≤ 57) :
    StdModel.digit b = some (b.val - 48) := by
  unfold StdModel.digit
  simp only [hb.1, hb.2, and_self, ↓reduceIte]

private theorem parseDigits_ascii_foldl (bound : Nat) :
    ∀ (bs : List Std.U8) (acc : Nat),
      (∀ b ∈ bs, 48 ≤ b.val ∧ b.val ≤ 57) →
      (bs.foldl (fun a b => a * 10 + (b.val - 48)) acc ≤ bound →
        StdModel.parseDigits 10 bound bs acc =
          .Ok (bs.foldl (fun a b => a * 10 + (b.val - 48)) acc)) ∧
      (bound < bs.foldl (fun a b => a * 10 + (b.val - 48)) acc →
        acc ≤ bound →
        StdModel.parseDigits 10 bound bs acc = .Err .posOverflow)
  | [], acc, _ => by
    constructor
    · intro _; rfl
    · intro hlt hle; simp only [List.foldl_nil] at hlt; omega
  | b :: rest, acc, hall => by
    have hb := hall b (by simp)
    have hrest : ∀ x ∈ rest, 48 ≤ x.val ∧ x.val ≤ 57 := fun x hx => hall x (by simp [hx])
    have hd_lt : b.val - 48 < 10 := by omega
    have hmono : ∀ (l : List Std.U8) (a : Nat),
        a ≤ l.foldl (fun acc x => acc * 10 + (x.val - 48)) a := by
      intro l
      induction l with
      | nil => intro a; exact Nat.le_refl a
      | cons x l' ihl =>
        intro a
        simp only [List.foldl_cons]
        exact Nat.le_trans (by omega) (ihl _)
    have hih := parseDigits_ascii_foldl bound rest (acc * 10 + (b.val - 48)) hrest
    constructor
    · intro hle
      simp only [List.foldl_cons] at hle ⊢
      have hstep_le : acc * 10 + (b.val - 48) ≤ bound :=
        Nat.le_trans (hmono rest _) hle
      rw [StdModel.parseDigits, stdmodel_digit_ascii b hb]
      simp only [hd_lt, hstep_le, ↓reduceIte]
      exact hih.1 hle
    · intro hgt _
      simp only [List.foldl_cons] at hgt
      rw [StdModel.parseDigits, stdmodel_digit_ascii b hb]
      simp only [hd_lt, ↓reduceIte]
      by_cases hstep : acc * 10 + (b.val - 48) ≤ bound
      · simp only [hstep, ↓reduceIte]
        exact hih.2 hgt hstep
      · simp only [hstep, ↓reduceIte]

private theorem biguint_decimalTail_ascii :
    ∀ (bs : List Std.U8) (acc : Nat),
      (∀ b ∈ bs, 48 ≤ b.val ∧ b.val ≤ 57) →
      num_bigint.biguint.BigUint.decimalTail bs acc =
        .Ok ⟨bs.foldl (fun a b => a * 10 + (b.val - 48)) acc⟩
  | [], acc, _ => rfl
  | b :: rest, acc, hall => by
    have hb := hall b (by simp)
    have hrest : ∀ x ∈ rest, 48 ≤ x.val ∧ x.val ≤ 57 := fun x hx => hall x (by simp [hx])
    have hne95 : b.val ≠ 95 := by omega
    rw [num_bigint.biguint.BigUint.decimalTail]
    simp only [hne95, ↓reduceIte, hb.1, hb.2, and_self, List.foldl_cons]
    rw [Nat.mul_comm 10 acc]
    exact biguint_decimalTail_ascii rest (acc * 10 + (b.val - 48)) hrest

private theorem biguint_parseDecimal_ascii (bs : List Std.U8) (hne : bs ≠ [])
    (hall : ∀ b ∈ bs, 48 ≤ b.val ∧ b.val ≤ 57) :
    num_bigint.biguint.BigUint.parseDecimal bs = .Ok ⟨natOfDigitBytes bs⟩ := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest =>
    have hb := hall b (by simp)
    have hrest : ∀ x ∈ rest, 48 ≤ x.val ∧ x.val ≤ 57 := fun x hx => hall x (by simp [hx])
    have hne43 : b.val ≠ 43 := by omega
    have hne95 : b.val ≠ 95 := by omega
    unfold num_bigint.biguint.BigUint.parseDecimal num_bigint.biguint.BigUint.decimalBody
      num_bigint.biguint.BigUint.decimalTail
    simp only [hne43, hne95, ↓reduceIte, hb.1, hb.2, and_self, natOfDigitBytes,
      List.foldl_cons, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
    exact biguint_decimalTail_ascii rest (b.val - 48) hrest

/-- Complete and sound characterization of extracted `Kernel.ingest.index` on any non-empty
ASCII-digit `Item.Number`: returns `Index.Small` when `natOfDigitBytes raw ≤ U64.max` and
`Index.Big` when `natOfDigitBytes raw > U64.max`, with exact value `indexToNat idx = natOfDigitBytes raw`.
There is no `u32` or `u64` cap at the `ingest.index` / `ingest.decode` layer. -/
theorem ingest_index_of_digits (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {s e : Std.U32} {raw : List Std.U8}
    (hitem : v.doc.items.val[v.index.val]? = some (.Number s e))
    (hns : NumberSliceAt v.text (.Number s e) raw)
    (hne : raw ≠ []) (hall : ∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57) :
    ∃ idx : Kernel.ingest.Index,
      Kernel.ingest.index v = .ok (.Ok idx) ∧
      indexToNat idx = natOfDigitBytes raw ∧
      (natOfDigitBytes raw ≤ U64.max → ∃ u, idx = .Small u ∧ u.val = natOfDigitBytes raw) ∧
      (U64.max < natOfDigitBytes raw → ∃ b, idx = .Big b ∧ b.val = natOfDigitBytes raw) := by
  obtain ⟨sl, hsl_val, hnat_dig⟩ := (json_value_natural_digits_spec w64 hitem hns).1 hall
  obtain ⟨b0, brest, hraw_cons⟩ := List.exists_cons_of_ne_nil hne
  have hb0 : 48 ≤ b0.val ∧ b0.val ≤ 57 := hall b0 (by rw [hraw_cons]; simp)
  have hne43 : b0.val ≠ 43 := by omega
  have hparse_eq : StdModel.parseUnsigned 10 U64.max sl = StdModel.parseDigits 10 U64.max raw 0 := by
    unfold StdModel.parseUnsigned
    rw [hsl_val, hraw_cons]
    simp only [hne43, ↓reduceIte]
  have hpdig := parseDigits_ascii_foldl U64.max raw 0 hall
  have hbig_parse : core.str.Str.parse
      Kernel.num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError sl =
      .ok (.Ok ⟨natOfDigitBytes raw⟩) := by
    unfold core.str.Str.parse Kernel.num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError
      num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str
    dsimp only
    rw [hsl_val, biguint_parseDecimal_ascii raw hne hall]
  unfold Kernel.ingest.index Kernel.json.Value.as_natural
  rw [hnat_dig, Std.bind_ok]
  dsimp only
  unfold core.str.Str.parse Kernel.U64.Insts.CoreStrTraitsFromStrParseIntError
    U64.Insts.CoreStrTraitsFromStrParseIntError.from_str
  dsimp only
  rw [hparse_eq]
  by_cases hle : natOfDigitBytes raw ≤ U64.max
  · have hok := hpdig.1 hle
    rw [hok]
    have hbound : List.foldl (fun a b => a * 10 + (b.val - 48)) 0 raw ≤ U64.max := hle
    dsimp only
    rw [dite_eq_left hbound]
    simp only [Std.bind_ok, core.result.Result.map_err]
    let u := U64.ofNatCore (natOfDigitBytes raw) (by
      have := hle
      simp only [U64.max, U64.numBits, UScalarTy.U64_numBits_eq] at this ⊢
      omega)
    refine ⟨.Small u, rfl, rfl, (fun _ => ⟨u, rfl, rfl⟩), fun hlt => by omega⟩
  · have hgt : U64.max < natOfDigitBytes raw := by omega
    have herr := hpdig.2 hgt (Nat.zero_le _)
    rw [herr]
    simp only [core.result.Result.map_err,
      Kernel.json.Value.as_natural.closure.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorBigUint.call_once,
      hbig_parse, core.result.Result.expect, Std.bind_tc_ok, Std.bind_ok]
    exact ⟨.Big ⟨natOfDigitBytes raw⟩, rfl, rfl, (fun hle' => by omega), fun _ => ⟨⟨natOfDigitBytes raw⟩, rfl, rfl⟩⟩

/-- `Kernel.ingest.index` rejects non-digit `Item.Number` tokens (such as `-1`, `1.0`, `1e0`)
with `.ok (.Err _)`. -/
theorem ingest_index_rejects_non_digit (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {s e : Std.U32} {raw : List Std.U8}
    (hitem : v.doc.items.val[v.index.val]? = some (.Number s e))
    (hns : NumberSliceAt v.text (.Number s e) raw)
    (hbad : ∃ b ∈ raw, ¬ (48 ≤ b.val ∧ b.val ≤ 57)) :
    ∃ err, Kernel.ingest.index v = .ok (.Err err) := by
  obtain ⟨err, herr⟩ := (json_value_natural_digits_spec w64 hitem hns).2 hbad
  unfold Kernel.ingest.index Kernel.json.Value.as_natural
  rw [herr, Std.bind_ok]
  simp only [Std.bind_ok]
  exact ⟨err, rfl⟩

/-- `Kernel.ingest.index` rejects any non-`Number` item (such as `Item.String` or `Item.Object`)
with `.ok (.Err _)`. -/
theorem ingest_index_rejects_non_number (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {item : Kernel.json.Item}
    (hitem : v.doc.items.val[v.index.val]? = some item)
    (hne : ∀ s e, item ≠ .Number s e) :
    ∃ err, Kernel.ingest.index v = .ok (.Err err) := by
  obtain ⟨err, herr⟩ := json_value_natural_digits_non_number w64 hitem hne
  unfold Kernel.ingest.index Kernel.json.Value.as_natural
  rw [herr, Std.bind_ok]
  simp only [Std.bind_ok]
  exact ⟨err, rfl⟩

/-- Document-invariant separation control 1: on a synthetic empty `Item.Number` (violating the
`Kernel.json.number` parser invariant), `natural_digits` succeeds vacuously and `as_natural`
panics at `.expect("digits form a natural number")`. -/
theorem json_as_natural_empty_number_panics (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {s e : Std.U32}
    (hitem : v.doc.items.val[v.index.val]? = some (.Number s e))
    (hns : NumberSliceAt v.text (.Number s e) []) :
    Kernel.json.Value.as_natural v = .fail .panic := by
  obtain ⟨sl, hsl_val, hnat_dig⟩ :=
    (json_value_natural_digits_spec w64 hitem hns).1 (fun _ hb => by cases hb)
  unfold Kernel.json.Value.as_natural
  rw [hnat_dig, Std.bind_ok]
  dsimp only
  unfold core.str.Str.parse Kernel.U64.Insts.CoreStrTraitsFromStrParseIntError
    U64.Insts.CoreStrTraitsFromStrParseIntError.from_str StdModel.parseUnsigned
  dsimp only
  rw [hsl_val]
  simp only [Std.bind_ok, core.result.Result.map_err,
    Kernel.json.Value.as_natural.closure.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorBigUint.call_once]
  unfold core.str.Str.parse Kernel.num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError
    num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str
    num_bigint.biguint.BigUint.parseDecimal num_bigint.biguint.BigUint.decimalBody
  dsimp only
  rw [hsl_val]
  simp [core.result.Result.expect]

/-- Document-invariant separation control 2: on a synthetic `"00"` `Item.Number` (violating
`Kernel.json.number`'s leading-zero check), `Kernel.ingest.index` accepts it as `Index.Small 0`.
Leading-zero rejection is therefore a `json.number` parser guarantee, not an `as_natural` check. -/
theorem ingest_index_leading_zero_without_parser (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {s e : Std.U32}
    (hitem : v.doc.items.val[v.index.val]? = some (.Number s e))
    (hns : NumberSliceAt v.text (.Number s e) [48#u8, 48#u8]) :
    Kernel.ingest.index v = .ok (.Ok (.Small 0#u64)) := by
  obtain ⟨idx, hidx, _, hsmall, _⟩ :=
    ingest_index_of_digits w64 hitem hns (by simp) (by
      intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide)
  have hval0 : natOfDigitBytes [48#u8, 48#u8] = 0 := by decide
  obtain ⟨u, rfl, hu⟩ := hsmall (by rw [hval0]; exact Nat.zero_le _)
  have hu0 : u = 0#u64 := UScalar.eq_of_val_eq (by rw [hu, hval0]; rfl)
  rwa [hu0] at hidx

/-- Index-bound control: `Kernel.ingest.index` accepts arbitrarily large nonnegative integers above
`U64.max` (here `2^64 = 18446744073709551616`) as `Index.Big`, showing `Name.str` (`in`, `pre`)
and `strVal` (`ie`) carry no `u32` or `u64` cap at the `ingest.decode` layer. -/
theorem ingest_index_accepts_above_u64_max (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {s e : Std.U32}
    (hitem : v.doc.items.val[v.index.val]? = some (.Number s e))
    (hns : NumberSliceAt v.text (.Number s e) (bytesOfChars "18446744073709551616".toList)) :
    Kernel.ingest.index v = .ok (.Ok (.Big ⟨18446744073709551616⟩)) := by
  have hall : ∀ b ∈ bytesOfChars "18446744073709551616".toList, 48 ≤ b.val ∧ b.val ≤ 57 := by
    decide
  have hne : bytesOfChars "18446744073709551616".toList ≠ [] := by decide
  have hval : natOfDigitBytes (bytesOfChars "18446744073709551616".toList) = 18446744073709551616 := by
    decide
  obtain ⟨idx, hidx, _, _, hbig⟩ := ingest_index_of_digits w64 hitem hns hne hall
  have hgt : U64.max < natOfDigitBytes (bytesOfChars "18446744073709551616".toList) := by
    rw [hval]; simp [U64.max, U64.numBits]
  obtain ⟨b, rfl, hb⟩ := hbig hgt
  rw [hval] at hb
  have hbeq : b = ⟨18446744073709551616⟩ := by cases b; simp only at hb; subst hb; rfl
  rwa [hbeq] at hidx

end LeapRefinement.Reader
