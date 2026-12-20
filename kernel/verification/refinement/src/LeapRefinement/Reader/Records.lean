module

public import LeapRefinement.Reader.JsonString
public import LeapRefinement.Reader.JsonObject

/-!
# Extracted Record Dispatch and `Other` Pass-Through Proofs

Record-local refinement proofs for the extracted NDJSON record decoder
(`Kernel.ingest.decode`, `Kernel.ingest.expression`), the term commit pass-through
(`Kernel.parse.Input.commit_term`), and the unhandled-`Other` rejection paths
(`Kernel.parse.Input.record`, `Kernel.parse.metadata`).

## Separation of Guarantees

- `ObjectMembersWF` and `NonObjectWF` package the assumed per-value structural
  document invariants for values in `Document.items` and `Document.links`.
- `ValueScannedString` packages the assumed scanned-string invariant for a
  `json.Value`, and `ValueNaturalDigits` packages the assumed non-empty
  ASCII-digit slice premise for natural-number tokens; establishing these
  invariants from `Kernel.json.Document.parse` and `Kernel.json.number` is
  outside this module.
- Everything proved here is proved directly against the extracted `Kernel.Funs`
  bodies without opaque assumptions on `fast_line_other`, `fast_lines_block`, or
  `ingest.blocks`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Helpers -/

/-- A `json.Value` whose item in `v.doc.items` is a scanned JSON string decoding
to the Unicode scalar list `out`. -/
def ValueScannedString (v : Kernel.json.Value) (out : List Char) : Prop :=
  ∃ item,
    v.doc.items.val[v.index.val]? = some item ∧
    ScannedStringAt v.text item out

/-- A `json.Value` whose item in `v.doc.items` is a `json.Item.Number` whose slice
in `v.text` is a non-empty list of ASCII digit bytes `raw`. -/
def ValueNaturalDigits (v : Kernel.json.Value) (raw : List Std.U8) : Prop :=
  ∃ s e,
    v.doc.items.val[v.index.val]? = some (.Number s e) ∧
    NumberSliceAt v.text (.Number s e) raw ∧
    raw ≠ [] ∧
    ∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57

private theorem json_value_item_of_get (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {item : Kernel.json.Item}
    (hitem : v.doc.items.val[v.index.val]? = some item) :
    Kernel.json.Value.item v = .ok item := by
  have hcast : (UScalar.cast .Usize v.index).val = v.index.val := by
    have hlt : v.index.val < 2 ^ 32 := by
      have := v.index.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, w64]
    exact Nat.mod_eq_of_lt (by omega)
  unfold Kernel.json.Value.item
  simp only [lift, Std.bind_ok]
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
    Slice.index_usize
  dsimp only
  have hx : v.doc.items.slice[UScalar.cast .Usize v.index]? = some item := by
    rw [← hcast] at hitem
    exact hitem
  rw [hx]

/-- `Kernel.json.Value.as_str` decodes any `ValueScannedString` into a `Cow Str String`
carrying the UTF-8 bytes of `out`. -/
theorem json_value_as_str_of_scanned (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {out : List Char}
    (hscan : ValueScannedString v out) :
    ∃ cow,
      Kernel.json.Value.as_str v = .ok (.Ok cow) ∧
      ((∃ s, cow = .Borrowed s ∧ s.val = bytesOfChars out) ∨
       (cow = .Owned (String.ofList out) ∧ (bytesOfChars out).length ≤ Usize.max)) := by
  obtain ⟨item, hitem, hs⟩ := hscan
  obtain ⟨cow, hdec, hcow⟩ := json_decode_of_scannedStringAt w64 hs
  refine ⟨cow, ?_, hcow⟩
  unfold Kernel.json.Value.as_str
  rw [json_value_item_of_get w64 hitem, Std.bind_ok, hdec]

/-- `Kernel.json.Value.as_str` rejects any non-string JSON item with `.ok (.Err _)`. -/
theorem json_value_as_str_rejects_non_string (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {item : Kernel.json.Item}
    (hitem : v.doc.items.val[v.index.val]? = some item)
    (hne : ∀ s e esc, item ≠ .String s e esc) :
    ∃ err, Kernel.json.Value.as_str v = .ok (.Err err) := by
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "expected string"
    (by simp [U32.max, U32.numBits]; decide)
  refine ⟨err, ?_⟩
  unfold Kernel.json.Value.as_str
  rw [json_value_item_of_get w64 hitem, Std.bind_ok]
  unfold Kernel.json.decode
  cases item with
  | String s e esc => exact absurd rfl (hne s e esc)
  | Null | Bool _ | Number _ _ | Array _ _ | Object _ _ =>
    dsimp only
    rw [herr, Std.bind_ok]

/-- `Kernel.ingest.index` on any `ValueNaturalDigits` returns `.Small` up to `U64.max`
and `.Big` strictly above `U64.max`, preserving `natOfDigitBytes raw`. -/
theorem ingest_index_of_valueNaturalDigits (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {raw : List Std.U8}
    (hnat : ValueNaturalDigits v raw) :
    ∃ idx : Kernel.ingest.Index,
      Kernel.ingest.index v = .ok (.Ok idx) ∧
      indexToNat idx = natOfDigitBytes raw ∧
      (natOfDigitBytes raw ≤ U64.max → ∃ u, idx = .Small u ∧ u.val = natOfDigitBytes raw) ∧
      (U64.max < natOfDigitBytes raw → ∃ b, idx = .Big b ∧ b.val = natOfDigitBytes raw) := by
  obtain ⟨s, e, hitem, hns, hne, hall⟩ := hnat
  exact ingest_index_of_digits w64 hitem hns hne hall

private theorem find?_eq_none_of_not_mem {ms : List (String × Kernel.json.Value)} {k : String}
    (hnot : ∀ w, (k, w) ∉ ms) :
    ms.find? (fun p => p.1 == k) = none := by
  apply List.find?_eq_none.mpr
  intro p hp
  cases p with
  | mk p1 p2 =>
    simp only [beq_iff_eq]
    intro heq
    subst heq
    exact hnot p2 hp

private theorem find?_eq_some_of_nodup {ms : List (String × Kernel.json.Value)}
    {k : String} {w : Kernel.json.Value}
    (hnodup : (ms.map Prod.fst).Nodup) (hmem : (k, w) ∈ ms) :
    ms.find? (fun p => p.1 == k) = some (k, w) := by
  induction ms with
  | nil => cases hmem
  | cons hd tl ih =>
    cases hd with
    | mk k' w' =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq
        simp only [List.find?_cons, beq_self_eq_true]
      · have hne : k' ≠ k := by
          intro h; subst h
          exact hnodup.1 (List.mem_map.mpr ⟨(k', w), htl, rfl⟩)
        have hbeq : (k' == k) = false := beq_false_of_ne hne
        simp only [List.find?_cons, hbeq]
        exact ih hnodup.2 htl

private theorem find?_some_key_mem {ms : List (String × Kernel.json.Value)}
    {k : String} {w : Kernel.json.Value}
    (h : (ms.find? (fun p => p.1 == k)).map Prod.snd = some w) :
    ms.find? (fun p => p.1 == k) = some (k, w) ∧ (k, w) ∈ ms := by
  cases hfind : ms.find? (fun p => p.1 == k) with
  | none => simp [hfind] at h
  | some p =>
    cases p with
    | mk p1 p2 =>
      have hp1 : p1 = k := by simpa using List.find?_some hfind
      have hp2 : p2 = w := by simpa [hfind] using h
      subst hp1; subst hp2
      exact ⟨rfl, List.mem_of_find?_eq_some hfind⟩

private theorem perm_two_of_mem_len_two {ms : List (String × Kernel.json.Value)}
    {k₁ k₂ : String} {w₁ w₂ : Kernel.json.Value}
    (hlen : ms.length = 2) (hne : k₁ ≠ k₂)
    (h1 : (k₁, w₁) ∈ ms) (h2 : (k₂, w₂) ∈ ms) :
    (ms.map Prod.fst).Perm [k₁, k₂] ∧ (ms.map Prod.fst).Nodup := by
  cases ms with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b tail =>
      cases tail with
      | cons _ _ => simp at hlen
      | nil =>
        rcases List.mem_cons.mp h1 with rfl | h1'
        · rcases List.mem_cons.mp h2 with heq | h2'
          · cases heq; exact absurd rfl hne
          · rcases List.mem_cons.mp h2' with rfl | hnil
            · refine ⟨List.Perm.refl _, ?_⟩
              simp [hne]
            · cases hnil
        · rcases List.mem_cons.mp h1' with rfl | hnil
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · refine ⟨List.Perm.swap k₁ k₂ [], ?_⟩
              simp [Ne.symm hne]
            · rcases List.mem_cons.mp h2' with heq | hnil'
              · cases heq; exact absurd rfl hne
              · cases hnil'
          · cases hnil

private theorem mem_of_perm_pair {ms : List (String × Kernel.json.Value)}
    {k₁ k₂ k : String} {w : Kernel.json.Value}
    (hperm : (ms.map Prod.fst).Perm [k₁, k₂]) (hmem : (k, w) ∈ ms) :
    k = k₁ ∨ k = k₂ := by
  have hk : k ∈ [k₁, k₂] := hperm.subset (List.mem_map.mpr ⟨(k, w), hmem, rfl⟩)
  simpa using hk

private theorem not_mem_of_perm_pair {ms : List (String × Kernel.json.Value)}
    {k₁ k₂ k : String}
    (hperm : (ms.map Prod.fst).Perm [k₁, k₂]) (hne1 : k ≠ k₁) (hne2 : k ≠ k₂) :
    ∀ w, (k, w) ∉ ms := by
  intro w hmem
  rcases mem_of_perm_pair hperm hmem with rfl | rfl
  · exact hne1 rfl
  · exact hne2 rfl

private theorem decode_closure_eq_get (v : Kernel.json.Value) (key : Str) :
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call v key =
      Kernel.json.Value.get v key := rfl

private theorem toStr_get_object (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (k : String) (hk : k.toByteArray.size ≤ U32.max) :
    Kernel.json.Value.get v (toStr k) = .ok ((ms.find? (fun p => p.1 == k)).map Prod.snd) :=
  json_value_get_object_toStr w64 hwf k hk

private theorem get_eq_none_of_not_mem (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (k : String) (hk : k.toByteArray.size ≤ U32.max)
    (hnot : ∀ w, (k, w) ∉ ms) :
    Kernel.json.Value.get v (toStr k) = .ok none := by
  rw [toStr_get_object w64 hwf k hk, find?_eq_none_of_not_mem hnot]
  rfl

private theorem get_eq_some_of_nodup (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (hnodup : (ms.map Prod.fst).Nodup)
    (k : String) (hk : k.toByteArray.size ≤ U32.max) {w : Kernel.json.Value}
    (hmem : (k, w) ∈ ms) :
    Kernel.json.Value.get v (toStr k) = .ok (some w) := by
  rw [toStr_get_object w64 hwf k hk, find?_eq_some_of_nodup hnodup hmem]
  rfl

private theorem u32_bound_short (s : String) (h : s.toByteArray.size ≤ 64) :
    s.toByteArray.size ≤ U32.max := by
  have hmax : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]
  omega

private theorem len_ne_two_of_eq (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (hlen : ms.length = 2) :
    ∃ vlen : Std.Usize,
      Kernel.json.Value.len v = .ok vlen ∧ (vlen != 2#usize) = false := by
  obtain ⟨vlen, hvlen, hvlen_val⟩ := json_value_len_of_object w64 hwf
  refine ⟨vlen, hvlen, ?_⟩
  simp only [bne_eq_false_iff_eq]
  apply UScalar.eq_of_val_eq
  rw [hvlen_val, hlen]
  rfl

private theorem len_ne_two_of_ne (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (hne : ms.length ≠ 2) :
    ∃ vlen : Std.Usize,
      Kernel.json.Value.len v = .ok vlen ∧ (vlen != 2#usize) = true := by
  obtain ⟨vlen, hvlen, hvlen_val⟩ := json_value_len_of_object w64 hwf
  refine ⟨vlen, hvlen, ?_⟩
  simp only [bne_iff_ne]
  intro heq
  have := congrArg UScalar.val heq
  rw [hvlen_val] at this
  exact hne this

private theorem len_ne_one_of_eq (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (hlen : ms.length = 1) :
    ∃ vlen : Std.Usize,
      Kernel.json.Value.len v = .ok vlen ∧ (vlen != 1#usize) = false := by
  obtain ⟨vlen, hvlen, hvlen_val⟩ := json_value_len_of_object w64 hwf
  refine ⟨vlen, hvlen, ?_⟩
  simp only [bne_eq_false_iff_eq]
  apply UScalar.eq_of_val_eq
  rw [hvlen_val, hlen]
  rfl

private theorem len_ne_one_of_ne (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (hne : ms.length ≠ 1) :
    ∃ vlen : Std.Usize,
      Kernel.json.Value.len v = .ok vlen ∧ (vlen != 1#usize) = true := by
  obtain ⟨vlen, hvlen, hvlen_val⟩ := json_value_len_of_object w64 hwf
  refine ⟨vlen, hvlen, ?_⟩
  simp only [bne_iff_ne]
  intro heq
  have := congrArg UScalar.val heq
  rw [hvlen_val] at this
  exact hne this

/-! ## Section 1: Extracted `Kernel.ingest.decode` Dispatch -/

/-- Parse failure from `Kernel.json.Document.parse` propagates directly out of
`Kernel.ingest.decode`. -/
theorem ingest_decode_parse_err
    {doc doc1 : Kernel.json.Document} {line : Str}
    {err : Kernel.error_ast.Error Kernel.error.Diagnostic}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Err err, doc1)) :
    Kernel.ingest.decode doc line = .ok (.Err err, doc1) := by
  unfold Kernel.ingest.decode
  rw [hparse, Std.bind_ok]
  rfl

/-- Any well-formed non-object JSON value decodes to `ingest.Record.Other v`,
because `json.Value.get` returns `none` for `"in"`, `"il"`, and `"ie"`. -/
theorem ingest_decode_other_of_non_object (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {v : Kernel.json.Value}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hno : NonObjectWF v) :
    Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1) := by
  unfold Kernel.ingest.decode
  rw [hparse, Std.bind_ok]
  simp only [uncurry, decode_closure_eq_get, json_value_get_non_object w64 hno,
    Std.bind_ok, core.option.Option.or, core.option.Option.is_some, Option.isSome,
    Bool.false_eq_true, ↓reduceIte]

/-- Any well-formed JSON object containing none of the index keys `"in"`, `"il"`,
or `"ie"` decodes to `ingest.Record.Other v`. -/
theorem ingest_decode_other_of_no_index_key (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {v : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hnoIn : ∀ w, ("in", w) ∉ ms)
    (hnoIl : ∀ w, ("il", w) ∉ ms)
    (hnoIe : ∀ w, ("ie", w) ∉ ms) :
    Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1) := by
  have hIn := get_eq_none_of_not_mem w64 hwf "in" (u32_bound_short _ (by decide)) hnoIn
  have hIl := get_eq_none_of_not_mem w64 hwf "il" (u32_bound_short _ (by decide)) hnoIl
  have hIe := get_eq_none_of_not_mem w64 hwf "ie" (u32_bound_short _ (by decide)) hnoIe
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call
  rw [hparse, Std.bind_ok]
  dsimp only [uncurry]
  rw [hIn, Std.bind_ok, hIl, Std.bind_ok, hIe, Std.bind_ok]
  simp only [core.option.Option.or, core.option.Option.is_some, Option.isSome,
    Bool.false_eq_true, ↓reduceIte, Std.bind_ok]

/-- When an object carries at least one index key (`"in"`, `"il"`, or `"ie"`) and its
member count is not `2`, `Kernel.ingest.decode` rejects it with `.ok (.Err _, doc1)`. -/
theorem ingest_decode_rejects_wrong_member_count (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {v : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hidx_key : (∃ w, ("in", w) ∈ ms) ∨ (∃ w, ("il", w) ∈ ms) ∨ (∃ w, ("ie", w) ∈ ms))
    (hne2 : ms.length ≠ 2) :
    ∃ err, Kernel.ingest.decode doc line = .ok (.Err err, doc1) := by
  have hIn := toStr_get_object w64 hwf "in" (u32_bound_short _ (by decide))
  have hIl := toStr_get_object w64 hwf "il" (u32_bound_short _ (by decide))
  have hIe := toStr_get_object w64 hwf "ie" (u32_bound_short _ (by decide))
  obtain ⟨vlen, hvlen, hne_true⟩ := len_ne_two_of_ne w64 hwf hne2
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr
    "record must contain exactly one constructor and its index"
    (u32_bound_short _ (by decide))
  have hsome_of_mem : ∀ k, (∃ w, (k, w) ∈ ms) →
      ∃ w, (ms.find? (fun p => p.1 == k)).map Prod.snd = some w := by
    rintro k ⟨w, hmem⟩
    cases hf : ms.find? (fun p => p.1 == k) with
    | none =>
      have := List.find?_eq_none.mp hf (k, w) hmem
      simp at this
    | some p => exact ⟨p.2, rfl⟩
  let oIn := (ms.find? (fun p => p.1 == "in")).map Prod.snd
  let oIl := (ms.find? (fun p => p.1 == "il")).map Prod.snd
  let oIe := (ms.find? (fun p => p.1 == "ie")).map Prod.snd
  have ho4_some : ∃ v1,
      (match (match oIn with | some x => some x | none => oIl) with
        | some x => some x | none => oIe) = some v1 := by
    rcases hidx_key with h1 | h2 | h3
    · obtain ⟨w, hw⟩ := hsome_of_mem "in" h1
      exact ⟨w, by simp [oIn, hw]⟩
    · obtain ⟨w, hw⟩ := hsome_of_mem "il" h2
      cases hoIn : oIn with
      | some w0 => exact ⟨w0, rfl⟩
      | none => exact ⟨w, by simp [oIl, hw]⟩
    · obtain ⟨w, hw⟩ := hsome_of_mem "ie" h3
      cases hoIn : oIn with
      | some w0 => exact ⟨w0, rfl⟩
      | none =>
        cases hoIl : oIl with
        | some w1 => exact ⟨w1, rfl⟩
        | none => exact ⟨w, by simp [oIe, hw]⟩
  obtain ⟨v1, hv1⟩ := ho4_some
  refine ⟨err, ?_⟩
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call
  rw [hparse, Std.bind_ok]
  dsimp only [uncurry]
  rw [hIn, Std.bind_ok, hIl, Std.bind_ok, hIe, Std.bind_ok]
  simp only [core.option.Option.or, Std.bind_ok]
  cases hoIn : oIn with
  | some w0 =>
    have hIn' : (ms.find? (fun p => p.1 == "in")).map Prod.snd = some w0 := hoIn
    simp only [hIn', core.option.Option.is_some, Option.isSome, ↓reduceIte, Std.bind_ok]
    rw [hvlen, Std.bind_ok, hne_true, ite_eq_left rfl, herr, Std.bind_ok]
  | none =>
    have hIn' : (ms.find? (fun p => p.1 == "in")).map Prod.snd = none := hoIn
    simp only [hIn', core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte]
    cases hoIl : oIl with
    | some w1 =>
      have hIl' : (ms.find? (fun p => p.1 == "il")).map Prod.snd = some w1 := hoIl
      simp only [hIl', ↓reduceIte, Std.bind_ok]
      rw [hvlen, Std.bind_ok, hne_true, ite_eq_left rfl, herr, Std.bind_ok]
    | none =>
      have hIl' : (ms.find? (fun p => p.1 == "il")).map Prod.snd = none := hoIl
      simp only [hIl', Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      have hIe' : (ms.find? (fun p => p.1 == "ie")).map Prod.snd = some v1 := by
        simpa [oIn, oIl, oIe, hoIn, hoIl] using hv1
      simp only [hIe']
      rw [hvlen, Std.bind_ok, hne_true, ite_eq_left rfl, herr, Std.bind_ok]

/-- Forward specification of `Kernel.ingest.decode` on a well-formed `Name.str` record
`{"in": id, "str": {"pre": pre, "str": s}}` (in either key order, raw or escaped keys,
with unbounded `Index` for `in` and `pre` and valid UTF-8 `Str` for `s`). -/
theorem ingest_decode_name_str_ok (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vIn vStrObj vPre vStr : Kernel.json.Value}
    {ms innerMs : List (String × Kernel.json.Value)}
    {inRaw preRaw : List Std.U8} {chars : List Char}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hlen : ms.length = 2)
    (hInMem : ("in", vIn) ∈ ms)
    (hStrMem : ("str", vStrObj) ∈ ms)
    (hInNat : ValueNaturalDigits vIn inRaw)
    (hwfInner : ObjectMembersWF vStrObj innerMs)
    (hlenInner : innerMs.length = 2)
    (hPreMem : ("pre", vPre) ∈ innerMs)
    (hInnerStrMem : ("str", vStr) ∈ innerMs)
    (hPreNat : ValueNaturalDigits vPre preRaw)
    (hStrScan : ValueScannedString vStr chars) :
    ∃ (idIdx preIdx : Kernel.ingest.Index) (s : Str),
      Kernel.ingest.decode doc line = .ok (.Ok (.Name idIdx preIdx (.Str s)), doc1) ∧
      indexToNat idIdx = natOfDigitBytes inRaw ∧
      indexToNat preIdx = natOfDigitBytes preRaw ∧
      s.val = bytesOfChars chars ∧
      (natOfDigitBytes inRaw ≤ U64.max → ∃ u, idIdx = .Small u ∧ u.val = natOfDigitBytes inRaw) ∧
      (U64.max < natOfDigitBytes inRaw → ∃ b, idIdx = .Big b ∧ b.val = natOfDigitBytes inRaw) ∧
      (natOfDigitBytes preRaw ≤ U64.max → ∃ u, preIdx = .Small u ∧ u.val = natOfDigitBytes preRaw) ∧
      (U64.max < natOfDigitBytes preRaw → ∃ b, preIdx = .Big b ∧ b.val = natOfDigitBytes preRaw) := by
  obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (by decide) hInMem hStrMem
  obtain ⟨hpermIn, hnodupIn⟩ := perm_two_of_mem_len_two hlenInner (by decide) hPreMem hInnerStrMem
  have hgetIn := get_eq_some_of_nodup w64 hwf hnodup "in" (u32_bound_short _ (by decide)) hInMem
  have hgetStr := get_eq_some_of_nodup w64 hwf hnodup "str" (u32_bound_short _ (by decide)) hStrMem
  have hgetIl := get_eq_none_of_not_mem w64 hwf "il" (u32_bound_short _ (by decide))
    (not_mem_of_perm_pair hperm (by decide) (by decide))
  have hgetIe := get_eq_none_of_not_mem w64 hwf "ie" (u32_bound_short _ (by decide))
    (not_mem_of_perm_pair hperm (by decide) (by decide))
  obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_two_of_eq w64 hwf hlen
  obtain ⟨idIdx, hidIdx, hidVal, hidSmall, hidBig⟩ := ingest_index_of_valueNaturalDigits w64 hInNat
  obtain ⟨preIdx, hpreIdx, hpreVal, hpreSmall, hpreBig⟩ := ingest_index_of_valueNaturalDigits w64 hPreNat
  have hexact : Kernel.ingest.exactly vStrObj
      (Array.to_slice (Array.make 2#usize [toStr "pre", toStr "str"])) = .ok (.Ok vStrObj) := by
    exact (ingest_exactly_name_str_spec w64 hwfInner).1
      ⟨hlenInner, ⟨vPre, hPreMem⟩, ⟨vStr, hInnerStrMem⟩⟩
  have hfieldPre : Kernel.json.Value.field vStrObj (toStr "pre") = .ok (.Ok vPre) :=
    json_value_field_of_get_some
      (get_eq_some_of_nodup w64 hwfInner hnodupIn "pre" (u32_bound_short _ (by decide)) hPreMem)
  have hfieldStr : Kernel.json.Value.field vStrObj (toStr "str") = .ok (.Ok vStr) :=
    json_value_field_of_get_some
      (get_eq_some_of_nodup w64 hwfInner hnodupIn "str" (u32_bound_short _ (by decide)) hInnerStrMem)
  obtain ⟨cow, hasStr, hcow⟩ := json_value_as_str_of_scanned w64 hStrScan
  obtain ⟨s, hbox, hsVal, _⟩ := boxStr_from_cow cow chars hcow
  refine ⟨idIdx, preIdx, s, ?_, hidVal, hpreVal, hsVal, hidSmall, hidBig, hpreSmall, hpreBig⟩
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call
  rw [hparse, Std.bind_ok]
  dsimp only [uncurry]
  rw [hgetIn, Std.bind_ok, hgetIl, Std.bind_ok, hgetIe, Std.bind_ok]
  simp only [core.option.Option.or, core.option.Option.is_some, Option.isSome, ↓reduceIte, Std.bind_ok]
  rw [hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true]
  rw [hidIdx, Std.bind_ok]
  dsimp only
  split
  · rw [hgetStr, Std.bind_ok]
    dsimp only [lift]
    rw [Std.bind_ok, hexact, Std.bind_ok]
    dsimp only
    rw [hfieldPre, Std.bind_ok]
    dsimp only
    rw [hfieldStr, Std.bind_ok]
    dsimp only
    rw [hasStr, Std.bind_ok]
    dsimp only
    unfold core.convert.IntoFrom.into
      Kernel.BoxStr.Insts.CoreConvertFromCow0StrString
    dsimp only
    rw [hbox, Std.bind_ok, Std.bind_ok]
    dsimp only
    rw [hpreIdx, Std.bind_ok]
  · contradiction
  · rename_i hne0 _; exact absurd rfl hne0

/-- Soundness (inversion) of `Kernel.ingest.decode` when it produces `Name idIdx preIdx (.Str s)`:
on a well-formed object `v`, the top-level object has exact key set `{"in", "str"}`,
`ingest.index` on the `"in"` value returns `idIdx`, the `"str"` payload cannot be a non-object,
and when the `"str"` payload is a well-formed object its exact key set is `{"pre", "str"}`,
`ingest.index` on `"pre"` returns `preIdx`, and `"str"` decodes to `s` (matching `bytesOfChars`
when scanned). -/
theorem ingest_decode_name_str_sound (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {v : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    {idIdx preIdx : Kernel.ingest.Index} {s : Str}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hok : Kernel.ingest.decode doc line = .ok (.Ok (.Name idIdx preIdx (.Str s)), doc1)) :
    ms.length = 2 ∧
    (ms.map Prod.fst).Perm ["in", "str"] ∧
    (ms.map Prod.fst).Nodup ∧
    ∃ vIn vStrObj,
      ("in", vIn) ∈ ms ∧
      ("str", vStrObj) ∈ ms ∧
      Kernel.ingest.index vIn = .ok (.Ok idIdx) ∧
      ¬ NonObjectWF vStrObj ∧
      (∀ innerMs, ObjectMembersWF vStrObj innerMs →
        innerMs.length = 2 ∧
        (innerMs.map Prod.fst).Perm ["pre", "str"] ∧
        (innerMs.map Prod.fst).Nodup ∧
        ∃ vPre vStr,
          ("pre", vPre) ∈ innerMs ∧
          ("str", vStr) ∈ innerMs ∧
          Kernel.ingest.index vPre = .ok (.Ok preIdx) ∧
          (∃ cow, Kernel.json.Value.as_str vStr = .ok (.Ok cow) ∧
            BoxStr.Insts.CoreConvertFromCow0StrString.from cow = .ok s) ∧
          (∀ chars, ValueScannedString vStr chars → s.val = bytesOfChars chars)) := by
  have hIn := toStr_get_object w64 hwf "in" (u32_bound_short _ (by decide))
  have hIl := toStr_get_object w64 hwf "il" (u32_bound_short _ (by decide))
  have hIe := toStr_get_object w64 hwf "ie" (u32_bound_short _ (by decide))
  have hStr := toStr_get_object w64 hwf "str" (u32_bound_short _ (by decide))
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call at hok
  rw [hparse, Std.bind_ok] at hok
  dsimp only [uncurry] at hok
  rw [hIn, Std.bind_ok, hIl, Std.bind_ok, hIe, Std.bind_ok] at hok
  simp only [core.option.Option.or, Std.bind_ok] at hok
  -- Must have `"in"` present (otherwise kind = 1 gives Level or Err, kind = 2 gives Expr or Err,
  -- or o4 = none gives Other).
  cases hInVal : (ms.find? (fun p => p.1 == "in")).map Prod.snd with
  | none =>
    simp only [hInVal, core.option.Option.is_some, Option.isSome, Bool.false_eq_true,
      ↓reduceIte] at hok
    cases hIlVal : (ms.find? (fun p => p.1 == "il")).map Prod.snd with
    | some vIl =>
      simp only [hIlVal, ↓reduceIte, Std.bind_ok] at hok
      obtain ⟨vlen, hvlen, _⟩ := json_value_len_of_object w64 hwf
      rw [hvlen, Std.bind_ok] at hok
      by_cases hne : (vlen != 2#usize) = true
      · rw [ite_eq_left hne] at hok
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        cases Result.ok_injective hok
      · rw [ite_eq_right hne] at hok
        obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
        cases r1 with
        | Err _ => cases Result.ok_injective hok
        | Ok _ =>
          dsimp only at hok
          obtain ⟨o6, _, hok⟩ := bind_eq_ok hok
          obtain ⟨sSum, hsSum, hok2⟩ := bind_eq_ok hok
          cases sSum with
          | inl _ => cases Result.ok_injective hok2
          | inr p =>
            have hp := Result.ok_injective hok2
            cases o6 with
            | some _ =>
              obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
              cases r2 with
              | Ok _ => cases Result.ok_injective hsSum
              | Err _ => cases Result.ok_injective hsSum; cases hp
            | none =>
              obtain ⟨o7, _, hsSum⟩ := bind_eq_ok hsSum
              cases o7 with
              | some _ =>
                obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
                cases r2 with
                | Ok _ => cases Result.ok_injective hsSum
                | Err _ => cases Result.ok_injective hsSum; cases hp
              | none =>
                obtain ⟨o8, _, hsSum⟩ := bind_eq_ok hsSum
                cases o8 with
                | some _ =>
                  obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
                  cases r2 with
                  | Ok _ => cases Result.ok_injective hsSum
                  | Err _ => cases Result.ok_injective hsSum; cases hp
                | none =>
                  obtain ⟨o9, _, hsSum⟩ := bind_eq_ok hsSum
                  cases o9 with
                  | some _ =>
                    obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
                    cases r2 with
                    | Ok _ => cases Result.ok_injective hsSum
                    | Err _ => cases Result.ok_injective hsSum; cases hp
                  | none =>
                    obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
                    cases Result.ok_injective hsSum; cases hp
    | none =>
      simp only [hIlVal, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hok
      cases hIeVal : (ms.find? (fun p => p.1 == "ie")).map Prod.snd with
      | none =>
        simp only [hIeVal] at hok
        cases Result.ok_injective hok
      | some vIe =>
        simp only [hIeVal] at hok
        obtain ⟨vlen, hvlen, _⟩ := json_value_len_of_object w64 hwf
        rw [hvlen, Std.bind_ok] at hok
        by_cases hne : (vlen != 2#usize) = true
        · rw [ite_eq_left hne] at hok
          obtain ⟨_, _, hok⟩ := bind_eq_ok hok
          cases Result.ok_injective hok
        · rw [ite_eq_right hne] at hok
          obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
          cases r1 with
          | Err _ => cases Result.ok_injective hok
          | Ok _ =>
            dsimp only at hok
            obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
            cases r2 with
            | Ok _ => cases Result.ok_injective hok
            | Err _ => cases Result.ok_injective hok
  | some vIn =>
    obtain ⟨_, hInMem⟩ := find?_some_key_mem hInVal
    simp only [hInVal, core.option.Option.is_some, Option.isSome, ↓reduceIte, Std.bind_ok] at hok
    obtain ⟨vlen, hvlen, hvlen_val⟩ := json_value_len_of_object w64 hwf
    rw [hvlen, Std.bind_ok] at hok
    have hlen : ms.length = 2 := by
      by_contra hne2
      obtain ⟨vlen', hvlen', hne_true⟩ := len_ne_two_of_ne w64 hwf hne2
      have hv_eq : vlen = vlen' := Result.ok_injective (hvlen.symm.trans hvlen')
      subst hv_eq
      rw [hne_true, ite_eq_left rfl] at hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      cases Result.ok_injective hok
    have hne_false : (vlen != 2#usize) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      rw [hvlen_val, hlen]; rfl
    rw [hne_false, ite_eq_right Bool.false_ne_true] at hok
    obtain ⟨r1, hr1, hok⟩ := bind_eq_ok hok
    cases r1 with
    | Err _ => cases Result.ok_injective hok
    | Ok idVal =>
      dsimp only at hok
      rw [hStr, Std.bind_ok] at hok
      cases hStrVal : (ms.find? (fun p => p.1 == "str")).map Prod.snd with
      | none =>
        -- In `none` branch, either `"num"` is `none` (Err) or `some` (produces `NamePart.Num` or Err)
        simp only [hStrVal] at hok
        exfalso
        obtain ⟨sSum, hsSum, hok2⟩ := bind_eq_ok hok
        cases sSum with
        | inl p =>
          cases p with
          | mk vp part =>
            obtain ⟨o7, _, hsSum⟩ := bind_eq_ok hsSum
            cases o7 with
            | none =>
              obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
              cases Result.ok_injective hsSum
            | some v2 =>
              dsimp only [lift] at hsSum
              rw [Std.bind_ok] at hsSum
              obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
              cases r2 with
              | Err _ => cases Result.ok_injective hsSum
              | Ok v3 =>
                obtain ⟨r3, _, hsSum⟩ := bind_eq_ok hsSum
                cases r3 with
                | Err _ => cases Result.ok_injective hsSum
                | Ok v4 =>
                  obtain ⟨r4, _, hsSum⟩ := bind_eq_ok hsSum
                  cases r4 with
                  | Err _ => cases Result.ok_injective hsSum
                  | Ok val1 =>
                    obtain ⟨i1, _, hsSum⟩ := bind_eq_ok hsSum
                    obtain ⟨r5, _, hsSum⟩ := bind_eq_ok hsSum
                    cases r5 with
                    | Err _ => cases Result.ok_injective hsSum
                    | Ok v5 =>
                      have hinj := Result.ok_injective hsSum
                      cases hinj
                      -- Now part = NamePart.Num i1, contradicts NamePart.Str s!
                      dsimp only at hok2
                      obtain ⟨r2', _, hok2⟩ := bind_eq_ok hok2
                      cases r2' with
                      | Err _ => cases Result.ok_injective hok2
                      | Ok _ => cases Result.ok_injective hok2
        | inr p =>
          have hp_eq := Result.ok_injective hok2
          obtain ⟨o7, _, hsSum⟩ := bind_eq_ok hsSum
          cases o7 with
          | none =>
            obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
            have := Result.ok_injective hsSum
            cases this
            cases hp_eq
          | some v2 =>
            dsimp only [lift] at hsSum
            rw [Std.bind_ok] at hsSum
            obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
            cases r2 with
            | Err _ => cases Result.ok_injective hsSum; cases hp_eq
            | Ok v3 =>
              obtain ⟨r3, _, hsSum⟩ := bind_eq_ok hsSum
              cases r3 with
              | Err _ => cases Result.ok_injective hsSum; cases hp_eq
              | Ok v4 =>
                obtain ⟨r4, _, hsSum⟩ := bind_eq_ok hsSum
                cases r4 with
                | Err _ => cases Result.ok_injective hsSum; cases hp_eq
                | Ok val1 =>
                  obtain ⟨i1, _, hsSum⟩ := bind_eq_ok hsSum
                  obtain ⟨r5, _, hsSum⟩ := bind_eq_ok hsSum
                  cases r5 with
                  | Err _ => cases Result.ok_injective hsSum; cases hp_eq
                  | Ok v5 => cases Result.ok_injective hsSum
      | some vStrObj =>
        obtain ⟨_, hStrMem⟩ := find?_some_key_mem hStrVal
        obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (by decide) hInMem hStrMem
        simp only [hStrVal] at hok
        obtain ⟨sSum, hsSum, hok2⟩ := bind_eq_ok hok
        dsimp only [lift] at hsSum
        rw [Std.bind_ok] at hsSum
        obtain ⟨r2, hr2, hsSum⟩ := bind_eq_ok hsSum
        cases r2 with
        | Err _ =>
          have := Result.ok_injective hsSum
          cases this
          cases Result.ok_injective hok2
        | Ok v3 =>
          obtain ⟨r3, hr3, hsSum⟩ := bind_eq_ok hsSum
          cases r3 with
          | Err _ =>
            have := Result.ok_injective hsSum
            cases this
            cases Result.ok_injective hok2
          | Ok v4 =>
            obtain ⟨r4, hr4, hsSum⟩ := bind_eq_ok hsSum
            cases r4 with
            | Err _ =>
              have := Result.ok_injective hsSum
              cases this
              cases Result.ok_injective hok2
            | Ok v5 =>
              obtain ⟨r5, hr5, hsSum⟩ := bind_eq_ok hsSum
              cases r5 with
              | Err _ =>
                have := Result.ok_injective hsSum
                cases this
                cases Result.ok_injective hok2
              | Ok cow =>
                obtain ⟨s2, hs2, hsSum⟩ := bind_eq_ok hsSum
                have hsSum_eq := Result.ok_injective hsSum
                cases hsSum_eq
                dsimp only at hok2
                obtain ⟨r2', hr2', hok2⟩ := bind_eq_ok hok2
                cases r2' with
                | Err _ => cases Result.ok_injective hok2
                | Ok preVal =>
                  have hfinal := Result.ok_injective hok2
                  cases hfinal
                  have hnoNonObj : ¬ NonObjectWF vStrObj := by
                    intro hno
                    have hkeys_ne : (Array.to_slice (Array.make 2#usize [toStr "pre", toStr "str"])).val ≠ [] := by
                      simp [Array.to_slice, Array.make]
                    obtain ⟨e, he⟩ := ingest_exactly_rejects_non_object_nonempty w64 hno _ hkeys_ne _ hr2
                    cases he
                  refine ⟨hlen, hperm, hnodup, vIn, vStrObj, hInMem, hStrMem, hr1, hnoNonObj, ?_⟩
                  intro innerMs hwfInner
                  have hks_nodup : (["pre", "str"] : List String).Nodup := by decide
                  have hks_len : (Array.to_slice (Array.make 2#usize [toStr "pre", toStr "str"])).val.length =
                      (["pre", "str"] : List String).length := by
                    simp [Array.to_slice, Array.make]
                  have hks_utf8 : ∀ (p : Nat) (hp : p < (["pre", "str"] : List String).length),
                      ((Array.to_slice (Array.make 2#usize [toStr "pre", toStr "str"])).val[p]'(by omega)).val =
                        bytesOfChars ((["pre", "str"] : List String)[p]'hp).toList := by
                    intro p hp
                    match p with
                    | 0 => exact toStr_val "pre" (u32_bound_short _ (by decide))
                    | 1 => exact toStr_val "str" (u32_bound_short _ (by decide))
                  obtain ⟨hv3_eq, hlenIn, hpermIn, hnodupIn⟩ :=
                    ingest_exactly_exact_key_set w64 hwfInner _ ["pre", "str"]
                      hks_nodup hks_len hks_utf8 hr2
                  rw [hv3_eq] at hr3 hr4
                  have hpre_mem_keys : "pre" ∈ innerMs.map Prod.fst := hpermIn.symm.subset (by simp)
                  have hstr_mem_keys : "str" ∈ innerMs.map Prod.fst := hpermIn.symm.subset (by simp)
                  obtain ⟨⟨kp, vPre⟩, hPreMem, rfl⟩ := List.mem_map.mp hpre_mem_keys
                  obtain ⟨⟨ks, vStr⟩, hInnerStrMem, rfl⟩ := List.mem_map.mp hstr_mem_keys
                  have hfPre : Kernel.json.Value.field vStrObj (toStr "pre") = .ok (.Ok vPre) :=
                    json_value_field_of_get_some
                      (get_eq_some_of_nodup w64 hwfInner hnodupIn "pre" (u32_bound_short _ (by decide)) hPreMem)
                  have hfStr : Kernel.json.Value.field vStrObj (toStr "str") = .ok (.Ok vStr) :=
                    json_value_field_of_get_some
                      (get_eq_some_of_nodup w64 hwfInner hnodupIn "str" (u32_bound_short _ (by decide)) hInnerStrMem)
                  have hv4_eq : v4 = vPre := by
                    have := Result.ok_injective (hr3.symm.trans hfPre)
                    cases this; rfl
                  have hv5_eq : v5 = vStr := by
                    have := Result.ok_injective (hr4.symm.trans hfStr)
                    cases this; rfl
                  rw [hv4_eq] at hr2'
                  rw [hv5_eq] at hr5
                  have hs2' : BoxStr.Insts.CoreConvertFromCow0StrString.from cow = .ok s := hs2
                  refine ⟨hlenIn, hpermIn, hnodupIn, vPre, vStr, hPreMem, hInnerStrMem, hr2',
                    ⟨cow, hr5, hs2'⟩, ?_⟩
                  intro chars hscan
                  obtain ⟨cow', hcow'_eq, hcow'_spec⟩ := json_value_as_str_of_scanned w64 hscan
                  have hcow_eq : cow = cow' := by
                    have := Result.ok_injective (hr5.symm.trans hcow'_eq)
                    cases this; rfl
                  subst hcow_eq
                  obtain ⟨s', hs'_box, hs'_val, _⟩ := boxStr_from_cow cow chars hcow'_spec
                  have hs_eq : s = s' := Result.ok_injective (hs2'.symm.trans hs'_box)
                  rw [hs_eq, hs'_val]

/-- Forward specification of `Kernel.ingest.decode` on a well-formed `Expr.strVal` record
`{"ie": id, "strVal": s}` (in either key order, raw or escaped keys, with unbounded
`Index` for `ie` and valid UTF-8 `Str` for `s`). -/
theorem ingest_decode_strVal_ok (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vIe vStr : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    {ieRaw : List Std.U8} {chars : List Char}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hlen : ms.length = 2)
    (hIeMem : ("ie", vIe) ∈ ms)
    (hStrValMem : ("strVal", vStr) ∈ ms)
    (hIeNat : ValueNaturalDigits vIe ieRaw)
    (hStrScan : ValueScannedString vStr chars) :
    ∃ (idIdx : Kernel.ingest.Index) (s : Str),
      Kernel.ingest.decode doc line = .ok (.Ok (.Expr idIdx (.Str s)), doc1) ∧
      indexToNat idIdx = natOfDigitBytes ieRaw ∧
      s.val = bytesOfChars chars ∧
      (natOfDigitBytes ieRaw ≤ U64.max → ∃ u, idIdx = .Small u ∧ u.val = natOfDigitBytes ieRaw) ∧
      (U64.max < natOfDigitBytes ieRaw → ∃ b, idIdx = .Big b ∧ b.val = natOfDigitBytes ieRaw) := by
  obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (by decide) hIeMem hStrValMem
  have hgetIe := get_eq_some_of_nodup w64 hwf hnodup "ie" (u32_bound_short _ (by decide)) hIeMem
  have hgetStrVal := get_eq_some_of_nodup w64 hwf hnodup "strVal" (u32_bound_short _ (by decide)) hStrValMem
  have hnone : ∀ k, k.toByteArray.size ≤ 64 → k ≠ "ie" → k ≠ "strVal" →
      Kernel.json.Value.get v (toStr k) = .ok none := fun k hk h1 h2 =>
    get_eq_none_of_not_mem w64 hwf k (u32_bound_short k hk) (not_mem_of_perm_pair hperm h1 h2)
  obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_two_of_eq w64 hwf hlen
  obtain ⟨idIdx, hidIdx, hidVal, hidSmall, hidBig⟩ := ingest_index_of_valueNaturalDigits w64 hIeNat
  obtain ⟨cow, hasStr, hcow⟩ := json_value_as_str_of_scanned w64 hStrScan
  obtain ⟨s, hbox, hsVal, _⟩ := boxStr_from_cow cow chars hcow
  refine ⟨idIdx, s, ?_, hidVal, hsVal, hidSmall, hidBig⟩
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call
  rw [hparse, Std.bind_ok]
  dsimp only [uncurry]
  rw [hnone "in" (by decide) (by decide) (by decide), Std.bind_ok,
    hnone "il" (by decide) (by decide) (by decide), Std.bind_ok,
    hgetIe, Std.bind_ok]
  simp only [core.option.Option.or, core.option.Option.is_some, Option.isSome,
    Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rw [hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true]
  rw [hidIdx, Std.bind_ok]
  dsimp only
  split
  · contradiction
  · contradiction
  · unfold Kernel.ingest.expression
    rw [hnone "bvar" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "sort" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "const" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "app" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "lam" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "forallE" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "letE" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "proj" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "natVal" (by decide) (by decide) (by decide), Std.bind_ok,
      hgetStrVal, Std.bind_ok]
    dsimp only
    rw [hasStr, Std.bind_ok]
    dsimp only
    unfold core.convert.IntoFrom.into Kernel.BoxStr.Insts.CoreConvertFromCow0StrString
    dsimp only
    rw [hbox, Std.bind_ok, Std.bind_ok]

private theorem ingest_expression_loop_inr_err
    (iter : Kernel.json.Elements) (v : Kernel.json.Value)
    (us : alloc.vec.Vec Kernel.ingest.Index) :
    ∀ res, Kernel.ingest.expression_loop iter v us = .ok res →
      ∀ r3, (res = .inr (.inl r3) ∨ res = .inr (.inr r3)) → ∃ e, r3 = .Err e := by
  have hgen :
      ∀ iter us res, Kernel.ingest.expression_loop iter v us = .ok res →
        ∀ r3, (res = .inr (.inl r3) ∨ res = .inr (.inr r3)) → ∃ e, r3 = .Err e := by
    apply Kernel.ingest.expression_loop.fixpoint_induct v
      (motive := fun f => ∀ iter us res, f iter us = .ok res →
        ∀ r3, (res = .inr (.inl r3) ∨ res = .inr (.inr r3)) → ∃ e, r3 = .Err e)
    · apply Lean.Order.admissible_pi; intro iter
      apply Lean.Order.admissible_pi; intro us
      apply Lean.Order.admissible_pi; intro res
      exact Lean.Order.admissible_apply
        (fun _ (g : alloc.vec.Vec Kernel.ingest.Index → _) =>
          g us = Result.ok res → ∀ r3, (res = .inr (.inl r3) ∨ res = .inr (.inr r3)) → ∃ e, r3 = .Err e)
        iter (admissible_apply_eq_ok us _ res)
    · intro f ih iter us res hres r3 hcases
      obtain ⟨⟨o, iter1⟩, _, hres⟩ := bind_eq_ok hres
      cases o with
      | none =>
        obtain ⟨r, _, hres⟩ := bind_eq_ok hres
        cases r with
        | Ok val =>
          obtain ⟨s, _, hres⟩ := bind_eq_ok hres
          have heq := Result.ok_injective hres
          rcases hcases with h1 | h2 <;> rw [← heq] at * <;> cases ‹_›
        | Err e =>
          have heq := Result.ok_injective hres
          rcases hcases with h1 | h2
          · rw [← heq] at h1; cases h1; exact ⟨e, rfl⟩
          · rw [← heq] at h2; cases h2
      | some v1 =>
        obtain ⟨r, _, hres⟩ := bind_eq_ok hres
        cases r with
        | Ok val =>
          obtain ⟨us1, _, hres⟩ := bind_eq_ok hres
          exact ih iter1 us1 res hres r3 hcases
        | Err e =>
          have heq := Result.ok_injective hres
          rcases hcases with h1 | h2
          · rw [← heq] at h1; cases h1
          · rw [← heq] at h2; cases h2; exact ⟨e, rfl⟩
  exact hgen iter us

private theorem ingest_expression_binder_ne_str (v1 : Kernel.json.Value) (lambda : Bool) (s : Str) :
    Kernel.ingest.expression.closure.Insts.CoreOpsFunctionFnPairValueBoolResultExprRecordErrorDiagnostic.call
      () (v1, lambda) ≠ .ok (.Ok (.Str s)) := by
  intro hok
  unfold Kernel.ingest.expression.closure.Insts.CoreOpsFunctionFnPairValueBoolResultExprRecordErrorDiagnostic.call at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨r, _, hok⟩ := bind_eq_ok hok
  cases r with
  | Err _ => cases Result.ok_injective hok
  | Ok _ =>
    obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
    cases r1 with
    | Err _ => cases Result.ok_injective hok
    | Ok _ =>
      obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
      cases r2 with
      | Err _ => cases Result.ok_injective hok
      | Ok _ =>
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        obtain ⟨b1, _, hok⟩ := bind_eq_ok hok
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hok
          obtain ⟨_, _, hok⟩ := bind_eq_ok hok
          cases Result.ok_injective hok
        | true =>
          simp only [↓reduceIte] at hok
          obtain ⟨r3, _, hok⟩ := bind_eq_ok hok
          cases r3 with
          | Err _ => cases Result.ok_injective hok
          | Ok _ =>
            obtain ⟨r4, _, hok⟩ := bind_eq_ok hok
            cases r4 with
            | Err _ => cases Result.ok_injective hok
            | Ok _ =>
              obtain ⟨r5, _, hok⟩ := bind_eq_ok hok
              cases r5 with
              | Ok _ => cases Result.ok_injective hok
              | Err _ => cases Result.ok_injective hok

/-- Helper: `Kernel.ingest.expression v = .ok (.Ok (.Str s))` on `ObjectMembersWF v ms`
requires `"strVal"` to be present and no earlier expression constructor key to be present,
and yields the decoded `Cow` and `Str`. -/
private theorem ingest_expression_str_sound (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)} {s : Str}
    (hwf : ObjectMembersWF v ms)
    (hok : Kernel.ingest.expression v = .ok (.Ok (.Str s))) :
    ∃ vStr,
      ("strVal", vStr) ∈ ms ∧
      (∃ cow, Kernel.json.Value.as_str vStr = .ok (.Ok cow) ∧
        BoxStr.Insts.CoreConvertFromCow0StrString.from cow = .ok s) ∧
      (∀ chars, ValueScannedString vStr chars → s.val = bytesOfChars chars) := by
  unfold Kernel.ingest.expression at hok
  obtain ⟨o0, _, hok⟩ := bind_eq_ok hok
  cases o0 with
  | some _ =>
    obtain ⟨r, _, hok⟩ := bind_eq_ok hok
    cases r with
    | Err _ => cases Result.ok_injective hok
    | Ok _ =>
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
      cases r2 with
      | Ok _ => cases Result.ok_injective hok
      | Err _ =>
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        cases Result.ok_injective hok
  | none =>
    obtain ⟨o1, _, hok⟩ := bind_eq_ok hok
    cases o1 with
    | some _ =>
      obtain ⟨r, _, hok⟩ := bind_eq_ok hok
      cases r with | Ok _ => cases Result.ok_injective hok | Err _ => cases Result.ok_injective hok
    | none =>
      obtain ⟨o2, _, hok⟩ := bind_eq_ok hok
      cases o2 with
      | some _ =>
        dsimp only [lift] at hok; rw [Std.bind_ok] at hok
        obtain ⟨r, _, hok⟩ := bind_eq_ok hok
        cases r with
        | Err _ => cases Result.ok_injective hok
        | Ok v2 =>
          obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
          cases r1 with
          | Err _ => cases Result.ok_injective hok
          | Ok _ =>
            obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
            cases r2 with
            | Err _ => cases Result.ok_injective hok
            | Ok e =>
              obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
              cases s1 with
              | inl p => cases Result.ok_injective hok
              | inr s2 =>
                cases s2 with
                | inl r3 =>
                  obtain ⟨err, rfl⟩ := ingest_expression_loop_inr_err e v2 _ _ hs1 r3 (Or.inl rfl)
                  cases Result.ok_injective hok
                | inr r3 =>
                  obtain ⟨err, rfl⟩ := ingest_expression_loop_inr_err e v2 _ _ hs1 r3 (Or.inr rfl)
                  cases Result.ok_injective hok
      | none =>
        obtain ⟨o3, _, hok⟩ := bind_eq_ok hok
        cases o3 with
        | some _ =>
          dsimp only [lift] at hok; rw [Std.bind_ok] at hok
          obtain ⟨r, _, hok⟩ := bind_eq_ok hok
          cases r with
          | Err _ => cases Result.ok_injective hok
          | Ok _ =>
            obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
            cases r1 with
            | Err _ => cases Result.ok_injective hok
            | Ok _ =>
              obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
              cases r2 with
              | Ok _ => cases Result.ok_injective hok
              | Err _ => cases Result.ok_injective hok
        | none =>
          obtain ⟨o4, _, hok⟩ := bind_eq_ok hok
          cases o4 with
          | some v1 => exact absurd hok (ingest_expression_binder_ne_str v1 true s)
          | none =>
            obtain ⟨o5, _, hok⟩ := bind_eq_ok hok
            cases o5 with
            | some v1 => exact absurd hok (ingest_expression_binder_ne_str v1 false s)
            | none =>
              obtain ⟨o6, _, hok⟩ := bind_eq_ok hok
              cases o6 with
              | some _ =>
                dsimp only [lift] at hok; rw [Std.bind_ok] at hok
                obtain ⟨r, _, hok⟩ := bind_eq_ok hok
                cases r with
                | Err _ => cases Result.ok_injective hok
                | Ok _ =>
                  obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
                  cases r1 with
                  | Err _ => cases Result.ok_injective hok
                  | Ok _ =>
                    obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
                    cases r2 with
                    | Err _ => cases Result.ok_injective hok
                    | Ok _ =>
                      obtain ⟨r3, _, hok⟩ := bind_eq_ok hok
                      cases r3 with
                      | Err _ => cases Result.ok_injective hok
                      | Ok _ =>
                        obtain ⟨r4, _, hok⟩ := bind_eq_ok hok
                        cases r4 with
                        | Err _ => cases Result.ok_injective hok
                        | Ok _ =>
                          obtain ⟨r5, _, hok⟩ := bind_eq_ok hok
                          cases r5 with
                          | Err _ => cases Result.ok_injective hok
                          | Ok _ =>
                            obtain ⟨r6, _, hok⟩ := bind_eq_ok hok
                            cases r6 with
                            | Ok _ => cases Result.ok_injective hok
                            | Err _ => cases Result.ok_injective hok
              | none =>
                obtain ⟨o7, _, hok⟩ := bind_eq_ok hok
                cases o7 with
                | some _ =>
                  dsimp only [lift] at hok; rw [Std.bind_ok] at hok
                  obtain ⟨r, _, hok⟩ := bind_eq_ok hok
                  cases r with
                  | Err _ => cases Result.ok_injective hok
                  | Ok _ =>
                    obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
                    cases r1 with
                    | Err _ => cases Result.ok_injective hok
                    | Ok _ =>
                      obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
                      cases r2 with
                      | Err _ => cases Result.ok_injective hok
                      | Ok _ =>
                        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                        obtain ⟨r4, _, hok⟩ := bind_eq_ok hok
                        cases r4 with
                        | Err _ =>
                          obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                          cases Result.ok_injective hok
                        | Ok _ =>
                          obtain ⟨r5, _, hok⟩ := bind_eq_ok hok
                          cases r5 with
                          | Err _ => cases Result.ok_injective hok
                          | Ok _ =>
                            obtain ⟨r6, _, hok⟩ := bind_eq_ok hok
                            cases r6 with
                            | Ok _ => cases Result.ok_injective hok
                            | Err _ => cases Result.ok_injective hok
                | none =>
                  obtain ⟨o8, _, hok⟩ := bind_eq_ok hok
                  cases o8 with
                  | some _ =>
                    obtain ⟨r, _, hok⟩ := bind_eq_ok hok
                    cases r with
                    | Err _ => cases Result.ok_injective hok
                    | Ok _ =>
                      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                      obtain ⟨b, _, hok⟩ := bind_eq_ok hok
                      cases b with
                      | true =>
                        simp only [↓reduceIte] at hok
                        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                        cases Result.ok_injective hok
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hok
                        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                        obtain ⟨⟨b2, _⟩, _, hok⟩ := bind_eq_ok hok
                        cases b2 with
                        | false =>
                          dsimp only [uncurry] at hok
                          rw [ite_eq_right Bool.false_ne_true] at hok
                          obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                          cases Result.ok_injective hok
                        | true =>
                          dsimp only [uncurry] at hok
                          rw [ite_eq_left rfl] at hok
                          obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                          obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                          obtain ⟨r2, _, hok⟩ := bind_eq_ok hok
                          cases r2 with
                          | Ok _ => cases Result.ok_injective hok
                          | Err _ =>
                            obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                            cases Result.ok_injective hok
                  | none =>
                    rw [toStr_get_object w64 hwf "strVal" (u32_bound_short _ (by decide)),
                      Std.bind_ok] at hok
                    cases hSV : (ms.find? (fun p => p.1 == "strVal")).map Prod.snd with
                    | none =>
                      rw [hSV] at hok
                      dsimp only at hok
                      obtain ⟨o10, _, hok⟩ := bind_eq_ok hok
                      cases o10 with
                      | none =>
                        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
                        cases Result.ok_injective hok
                      | some _ =>
                        dsimp only [lift] at hok; rw [Std.bind_ok] at hok
                        obtain ⟨r, _, hok⟩ := bind_eq_ok hok
                        cases r with
                        | Err _ => cases Result.ok_injective hok
                        | Ok _ =>
                          obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
                          cases r1 with
                          | Ok _ => cases Result.ok_injective hok
                          | Err _ => cases Result.ok_injective hok
                    | some vStr =>
                      obtain ⟨_, hStrValMem⟩ := find?_some_key_mem hSV
                      rw [hSV] at hok
                      dsimp only at hok
                      obtain ⟨r, hr, hok⟩ := bind_eq_ok hok
                      cases r with
                      | Err _ => cases Result.ok_injective hok
                      | Ok cow =>
                        obtain ⟨s', hs', hok⟩ := bind_eq_ok hok
                        have hEq := Result.ok_injective hok
                        cases hEq
                        have hs'' : BoxStr.Insts.CoreConvertFromCow0StrString.from cow = .ok s := hs'
                        refine ⟨vStr, hStrValMem, ⟨cow, hr, hs''⟩, ?_⟩
                        intro chars hscan
                        obtain ⟨cow', hcow'_eq, hcow'_spec⟩ := json_value_as_str_of_scanned w64 hscan
                        have hcow_eq : cow = cow' := by
                          have := Result.ok_injective (hr.symm.trans hcow'_eq)
                          cases this; rfl
                        subst hcow_eq
                        obtain ⟨s2, hs2_box, hs2_val, _⟩ := boxStr_from_cow cow chars hcow'_spec
                        have := Result.ok_injective (hs''.symm.trans hs2_box)
                        rw [this, hs2_val]

/-- Soundness (inversion) of `Kernel.ingest.decode` when it produces `Expr idIdx (.Str s)`:
on a well-formed object `v`, the object has exact key set `{"ie", "strVal"}`, `"in"` and `"il"`
are absent, `ingest.index` on the `"ie"` value returns `idIdx`, and `"strVal"` decodes to `s`. -/
theorem ingest_decode_strVal_sound (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {v : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    {idIdx : Kernel.ingest.Index} {s : Str}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hok : Kernel.ingest.decode doc line = .ok (.Ok (.Expr idIdx (.Str s)), doc1)) :
    ms.length = 2 ∧
    (ms.map Prod.fst).Perm ["ie", "strVal"] ∧
    (ms.map Prod.fst).Nodup ∧
    (∀ w, ("in", w) ∉ ms) ∧
    (∀ w, ("il", w) ∉ ms) ∧
    ∃ vIe vStr,
      ("ie", vIe) ∈ ms ∧
      ("strVal", vStr) ∈ ms ∧
      Kernel.ingest.index vIe = .ok (.Ok idIdx) ∧
      (∃ cow, Kernel.json.Value.as_str vStr = .ok (.Ok cow) ∧
        BoxStr.Insts.CoreConvertFromCow0StrString.from cow = .ok s) ∧
      (∀ chars, ValueScannedString vStr chars → s.val = bytesOfChars chars) := by
  have hIn := toStr_get_object w64 hwf "in" (u32_bound_short _ (by decide))
  have hIl := toStr_get_object w64 hwf "il" (u32_bound_short _ (by decide))
  have hIe := toStr_get_object w64 hwf "ie" (u32_bound_short _ (by decide))
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call at hok
  rw [hparse, Std.bind_ok] at hok
  dsimp only [uncurry] at hok
  rw [hIn, Std.bind_ok, hIl, Std.bind_ok, hIe, Std.bind_ok] at hok
  simp only [core.option.Option.or, Std.bind_ok] at hok
  cases hInVal : (ms.find? (fun p => p.1 == "in")).map Prod.snd with
  | some vIn =>
    -- kind = 0 produces Name or Err, never Expr!
    simp only [hInVal, core.option.Option.is_some, Option.isSome, ↓reduceIte, Std.bind_ok] at hok
    obtain ⟨vlen, hvlen, _⟩ := json_value_len_of_object w64 hwf
    rw [hvlen, Std.bind_ok] at hok
    by_cases hne : (vlen != 2#usize) = true
    · rw [ite_eq_left hne] at hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      cases Result.ok_injective hok
    · rw [ite_eq_right hne] at hok
      obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
      cases r1 with
      | Err _ => cases Result.ok_injective hok
      | Ok _ =>
        dsimp only at hok
        obtain ⟨o6, _, hok⟩ := bind_eq_ok hok
        obtain ⟨sSum, hsSum, hok2⟩ := bind_eq_ok hok
        cases sSum with
        | inl p =>
          obtain ⟨r2, _, hok2⟩ := bind_eq_ok hok2
          cases r2 with
          | Ok _ => cases Result.ok_injective hok2
          | Err _ => cases Result.ok_injective hok2
        | inr p =>
          have hp := Result.ok_injective hok2
          cases o6 with
          | none =>
            obtain ⟨o7, _, hsSum⟩ := bind_eq_ok hsSum
            cases o7 with
            | none =>
              obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
              cases Result.ok_injective hsSum; cases hp
            | some _ =>
              dsimp only [lift] at hsSum; rw [Std.bind_ok] at hsSum
              obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
              cases r2 with
              | Err _ => cases Result.ok_injective hsSum; cases hp
              | Ok _ =>
                obtain ⟨r3, _, hsSum⟩ := bind_eq_ok hsSum
                cases r3 with
                | Err _ => cases Result.ok_injective hsSum; cases hp
                | Ok _ =>
                  obtain ⟨r4, _, hsSum⟩ := bind_eq_ok hsSum
                  cases r4 with
                  | Err _ => cases Result.ok_injective hsSum; cases hp
                  | Ok _ =>
                    obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
                    obtain ⟨r5, _, hsSum⟩ := bind_eq_ok hsSum
                    cases r5 with
                    | Err _ => cases Result.ok_injective hsSum; cases hp
                    | Ok _ => cases Result.ok_injective hsSum
          | some _ =>
            dsimp only [lift] at hsSum; rw [Std.bind_ok] at hsSum
            obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
            cases r2 with
            | Err _ => cases Result.ok_injective hsSum; cases hp
            | Ok _ =>
              obtain ⟨r3, _, hsSum⟩ := bind_eq_ok hsSum
              cases r3 with
              | Err _ => cases Result.ok_injective hsSum; cases hp
              | Ok _ =>
                obtain ⟨r4, _, hsSum⟩ := bind_eq_ok hsSum
                cases r4 with
                | Err _ => cases Result.ok_injective hsSum; cases hp
                | Ok _ =>
                  obtain ⟨r5, _, hsSum⟩ := bind_eq_ok hsSum
                  cases r5 with
                  | Err _ => cases Result.ok_injective hsSum; cases hp
                  | Ok _ =>
                    obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
                    cases Result.ok_injective hsSum
  | none =>
    simp only [hInVal, core.option.Option.is_some, Option.isSome, Bool.false_eq_true,
      ↓reduceIte] at hok
    cases hIlVal : (ms.find? (fun p => p.1 == "il")).map Prod.snd with
    | some vIl =>
      -- kind = 1 produces Level or Err, never Expr!
      simp only [hIlVal, ↓reduceIte, Std.bind_ok] at hok
      obtain ⟨vlen, hvlen, _⟩ := json_value_len_of_object w64 hwf
      rw [hvlen, Std.bind_ok] at hok
      by_cases hne : (vlen != 2#usize) = true
      · rw [ite_eq_left hne] at hok
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        cases Result.ok_injective hok
      · rw [ite_eq_right hne] at hok
        obtain ⟨r1, _, hok⟩ := bind_eq_ok hok
        cases r1 with
        | Err _ => cases Result.ok_injective hok
        | Ok _ =>
          dsimp only at hok
          obtain ⟨o6, _, hok⟩ := bind_eq_ok hok
          obtain ⟨sSum, hsSum, hok2⟩ := bind_eq_ok hok
          cases sSum with
          | inl _ => cases Result.ok_injective hok2
          | inr p =>
            have hp := Result.ok_injective hok2
            cases o6 with
            | some _ =>
              obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
              cases r2 with
              | Ok _ => cases Result.ok_injective hsSum
              | Err _ => cases Result.ok_injective hsSum; cases hp
            | none =>
              obtain ⟨o7, _, hsSum⟩ := bind_eq_ok hsSum
              cases o7 with
              | some _ =>
                obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
                cases r2 with
                | Ok _ => cases Result.ok_injective hsSum
                | Err _ => cases Result.ok_injective hsSum; cases hp
              | none =>
                obtain ⟨o8, _, hsSum⟩ := bind_eq_ok hsSum
                cases o8 with
                | some _ =>
                  obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
                  cases r2 with
                  | Ok _ => cases Result.ok_injective hsSum
                  | Err _ => cases Result.ok_injective hsSum; cases hp
                | none =>
                  obtain ⟨o9, _, hsSum⟩ := bind_eq_ok hsSum
                  cases o9 with
                  | some _ =>
                    obtain ⟨r2, _, hsSum⟩ := bind_eq_ok hsSum
                    cases r2 with
                    | Ok _ => cases Result.ok_injective hsSum
                    | Err _ => cases Result.ok_injective hsSum; cases hp
                  | none =>
                    obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
                    cases Result.ok_injective hsSum; cases hp
    | none =>
      simp only [hIlVal, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hok
      cases hIeVal : (ms.find? (fun p => p.1 == "ie")).map Prod.snd with
      | none =>
        simp only [hIeVal] at hok
        cases Result.ok_injective hok
      | some vIe =>
        obtain ⟨_, hIeMem⟩ := find?_some_key_mem hIeVal
        simp only [hIeVal] at hok
        obtain ⟨vlen, hvlen, hvlen_val⟩ := json_value_len_of_object w64 hwf
        rw [hvlen, Std.bind_ok] at hok
        have hlen : ms.length = 2 := by
          by_contra hne2
          obtain ⟨vlen', hvlen', hne_true⟩ := len_ne_two_of_ne w64 hwf hne2
          have hv_eq : vlen = vlen' := Result.ok_injective (hvlen.symm.trans hvlen')
          subst hv_eq
          rw [hne_true, ite_eq_left rfl] at hok
          obtain ⟨_, _, hok⟩ := bind_eq_ok hok
          cases Result.ok_injective hok
        have hne_false : (vlen != 2#usize) = false := by
          simp only [bne_eq_false_iff_eq]
          apply UScalar.eq_of_val_eq
          rw [hvlen_val, hlen]; rfl
        rw [hne_false, ite_eq_right Bool.false_ne_true] at hok
        obtain ⟨r1, hr1, hok⟩ := bind_eq_ok hok
        cases r1 with
        | Err _ => cases Result.ok_injective hok
        | Ok idVal =>
          dsimp only at hok
          obtain ⟨r2, hr2, hok⟩ := bind_eq_ok hok
          cases r2 with
          | Err _ => cases Result.ok_injective hok
          | Ok exprVal =>
            have hfinal := Result.ok_injective hok
            cases hfinal
            obtain ⟨vStr, hStrValMem, hcow, hscan⟩ := ingest_expression_str_sound w64 hwf hr2
            obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (by decide) hIeMem hStrValMem
            refine ⟨hlen, hperm, hnodup,
              not_mem_of_perm_pair hperm (by decide) (by decide),
              not_mem_of_perm_pair hperm (by decide) (by decide),
              vIe, vStr, hIeMem, hStrValMem, hr1, hcow, hscan⟩

/-! ### Cross-Tag and Malformed Rejections in `Kernel.ingest.decode` -/

/-- Any two-key object carrying `"in"` (valid natural index) paired with a second key
that is neither `"str"` nor `"num"` (including cross-tag pairs `{"in", "il"}`,
`{"in", "ie"}`, and `{"in", "strVal"}`) is rejected with `"unknown name constructor"`. -/
theorem ingest_decode_rejects_in_unknown_ctor (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vIn vOther : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    {otherKey : String} {inRaw : List Std.U8}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hlen : ms.length = 2)
    (hneIn : otherKey ≠ "in")
    (hneStr : otherKey ≠ "str")
    (hneNum : otherKey ≠ "num")
    (hInMem : ("in", vIn) ∈ ms)
    (hOtherMem : (otherKey, vOther) ∈ ms)
    (hInNat : ValueNaturalDigits vIn inRaw) :
    ∃ err, Kernel.ingest.decode doc line = .ok (.Err err, doc1) := by
  obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (Ne.symm hneIn) hInMem hOtherMem
  have hgetIn := get_eq_some_of_nodup w64 hwf hnodup "in" (u32_bound_short _ (by decide)) hInMem
  have hgetStr := get_eq_none_of_not_mem w64 hwf "str" (u32_bound_short _ (by decide))
    (not_mem_of_perm_pair hperm (by decide) (Ne.symm hneStr))
  have hgetNum := get_eq_none_of_not_mem w64 hwf "num" (u32_bound_short _ (by decide))
    (not_mem_of_perm_pair hperm (by decide) (Ne.symm hneNum))
  obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_two_of_eq w64 hwf hlen
  obtain ⟨idIdx, hidIdx, _, _, _⟩ := ingest_index_of_valueNaturalDigits w64 hInNat
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "unknown name constructor"
    (u32_bound_short _ (by decide))
  refine ⟨err, ?_⟩
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call
  rw [hparse, Std.bind_ok]
  dsimp only [uncurry]
  rw [hgetIn, Std.bind_ok, toStr_get_object w64 hwf "il" (u32_bound_short _ (by decide)), Std.bind_ok,
    toStr_get_object w64 hwf "ie" (u32_bound_short _ (by decide)), Std.bind_ok]
  simp only [core.option.Option.or, core.option.Option.is_some, Option.isSome, ↓reduceIte, Std.bind_ok]
  rw [hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true, hidIdx, Std.bind_ok]
  dsimp only
  split
  · rw [hgetStr, Std.bind_ok, hgetNum, Std.bind_ok, herr, Std.bind_ok, Std.bind_ok]
  · contradiction
  · rename_i hne0 _; exact absurd rfl hne0

/-- Any two-key object carrying `"ie"` (valid natural index) paired with a second key
that is none of the expression constructors (such as `"str"`, `"num"`, `"succ"`, `"foo"`)
is rejected with `"unknown expression constructor"`. -/
theorem ingest_decode_rejects_ie_unknown_ctor (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vIe vOther : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    {otherKey : String} {ieRaw : List Std.U8}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hlen : ms.length = 2)
    (hneIe : otherKey ≠ "ie")
    (hnotTag : otherKey ∉ (["in", "il", "bvar", "sort", "const", "app", "lam",
      "forallE", "letE", "proj", "natVal", "strVal", "mdata"] : List String))
    (hIeMem : ("ie", vIe) ∈ ms)
    (hOtherMem : (otherKey, vOther) ∈ ms)
    (hIeNat : ValueNaturalDigits vIe ieRaw) :
    ∃ err, Kernel.ingest.decode doc line = .ok (.Err err, doc1) := by
  obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (Ne.symm hneIe) hIeMem hOtherMem
  have hgetIe := get_eq_some_of_nodup w64 hwf hnodup "ie" (u32_bound_short _ (by decide)) hIeMem
  have hnone : ∀ k, k.toByteArray.size ≤ 64 → k ≠ "ie" → k ≠ otherKey →
      Kernel.json.Value.get v (toStr k) = .ok none := fun k hk h1 h2 =>
    get_eq_none_of_not_mem w64 hwf k (u32_bound_short k hk) (not_mem_of_perm_pair hperm h1 h2)
  have hneOfMem : ∀ k, k ∈ (["in", "il", "bvar", "sort", "const", "app", "lam",
      "forallE", "letE", "proj", "natVal", "strVal", "mdata"] : List String) → k ≠ otherKey := by
    intro k hk heq; subst heq; exact hnotTag hk
  obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_two_of_eq w64 hwf hlen
  obtain ⟨idIdx, hidIdx, _, _, _⟩ := ingest_index_of_valueNaturalDigits w64 hIeNat
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "unknown expression constructor"
    (u32_bound_short _ (by decide))
  refine ⟨err, ?_⟩
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call
  rw [hparse, Std.bind_ok]
  dsimp only [uncurry]
  rw [hnone "in" (by decide) (by decide) (hneOfMem "in" (by simp)), Std.bind_ok,
    hnone "il" (by decide) (by decide) (hneOfMem "il" (by simp)), Std.bind_ok,
    hgetIe, Std.bind_ok]
  simp only [core.option.Option.or, core.option.Option.is_some, Option.isSome,
    Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rw [hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true, hidIdx, Std.bind_ok]
  dsimp only
  split
  · contradiction
  · contradiction
  · unfold Kernel.ingest.expression
    rw [hnone "bvar" (by decide) (by decide) (hneOfMem "bvar" (by simp)), Std.bind_ok,
      hnone "sort" (by decide) (by decide) (hneOfMem "sort" (by simp)), Std.bind_ok,
      hnone "const" (by decide) (by decide) (hneOfMem "const" (by simp)), Std.bind_ok,
      hnone "app" (by decide) (by decide) (hneOfMem "app" (by simp)), Std.bind_ok,
      hnone "lam" (by decide) (by decide) (hneOfMem "lam" (by simp)), Std.bind_ok,
      hnone "forallE" (by decide) (by decide) (hneOfMem "forallE" (by simp)), Std.bind_ok,
      hnone "letE" (by decide) (by decide) (hneOfMem "letE" (by simp)), Std.bind_ok,
      hnone "proj" (by decide) (by decide) (hneOfMem "proj" (by simp)), Std.bind_ok,
      hnone "natVal" (by decide) (by decide) (hneOfMem "natVal" (by simp)), Std.bind_ok,
      hnone "strVal" (by decide) (by decide) (hneOfMem "strVal" (by simp)), Std.bind_ok,
      hnone "mdata" (by decide) (by decide) (hneOfMem "mdata" (by simp)), Std.bind_ok,
      herr, Std.bind_ok, Std.bind_ok]

/-- `Kernel.ingest.decode` rejects a `Name.str` record whose `"str"` payload is a non-object
value: no `.ok (.Ok _, _)` is possible and `doc1` is preserved. -/
theorem ingest_decode_rejects_name_str_non_object_payload (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vIn vStrObj : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)} {inRaw : List Std.U8}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hlen : ms.length = 2)
    (hInMem : ("in", vIn) ∈ ms)
    (hStrMem : ("str", vStrObj) ∈ ms)
    (hInNat : ValueNaturalDigits vIn inRaw)
    (hno : NonObjectWF vStrObj) :
    ∀ res, Kernel.ingest.decode doc line = .ok res →
      (∃ err, res.1 = .Err err) ∧ res.2 = doc1 := by
  obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (by decide) hInMem hStrMem
  have hgetIn := get_eq_some_of_nodup w64 hwf hnodup "in" (u32_bound_short _ (by decide)) hInMem
  have hgetStr := get_eq_some_of_nodup w64 hwf hnodup "str" (u32_bound_short _ (by decide)) hStrMem
  have hgetIl := get_eq_none_of_not_mem w64 hwf "il" (u32_bound_short _ (by decide))
    (not_mem_of_perm_pair hperm (by decide) (by decide))
  have hgetIe := get_eq_none_of_not_mem w64 hwf "ie" (u32_bound_short _ (by decide))
    (not_mem_of_perm_pair hperm (by decide) (by decide))
  obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_two_of_eq w64 hwf hlen
  obtain ⟨idIdx, hidIdx, _, _, _⟩ := ingest_index_of_valueNaturalDigits w64 hInNat
  intro res hres
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call at hres
  rw [hparse, Std.bind_ok] at hres
  dsimp only [uncurry] at hres
  rw [hgetIn, Std.bind_ok, hgetIl, Std.bind_ok, hgetIe, Std.bind_ok] at hres
  simp only [core.option.Option.or, core.option.Option.is_some, Option.isSome, ↓reduceIte, Std.bind_ok] at hres
  rw [hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true, hidIdx, Std.bind_ok] at hres
  dsimp only at hres
  rw [hgetStr, Std.bind_ok] at hres
  obtain ⟨sSum, hsSum, hres2⟩ := bind_eq_ok hres
  dsimp only [lift] at hsSum
  rw [Std.bind_ok] at hsSum
  obtain ⟨r2, hr2, hsSum⟩ := bind_eq_ok hsSum
  have hkeys_ne : (Array.to_slice (Array.make 2#usize [toStr "pre", toStr "str"])).val ≠ [] := by
    simp [Array.to_slice, Array.make]
  obtain ⟨e, rfl⟩ := ingest_exactly_rejects_non_object_nonempty w64 hno _ hkeys_ne r2 hr2
  have hsEq := Result.ok_injective hsSum
  rw [← hsEq] at hres2
  have hresEq := Result.ok_injective hres2
  rw [← hresEq]
  exact ⟨⟨e, rfl⟩, rfl⟩

/-- Partial-correctness rejection for `Name.str` with malformed inner fields: if
`Kernel.ingest.decode` returns `.ok res` on a `Name.str` record whose `"str"` object does not
have exact fields `{"pre", "str"}`, then `res.1 = .Err _` and `res.2 = doc1` (the error branch
formats its diagnostic via `alloc.fmt.format`). -/
theorem ingest_decode_rejects_name_str_bad_inner_fields (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vIn vStrObj : Kernel.json.Value}
    {ms innerMs : List (String × Kernel.json.Value)} {inRaw : List Std.U8}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hlen : ms.length = 2)
    (hInMem : ("in", vIn) ∈ ms)
    (hStrMem : ("str", vStrObj) ∈ ms)
    (hInNat : ValueNaturalDigits vIn inRaw)
    (hwfInner : ObjectMembersWF vStrObj innerMs)
    (hbad : innerMs.length ≠ 2 ∨ (∀ w, ("pre", w) ∉ innerMs) ∨ (∀ w, ("str", w) ∉ innerMs)) :
    ∀ res, Kernel.ingest.decode doc line = .ok res →
      (∃ err, res.1 = .Err err) ∧ res.2 = doc1 := by
  obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (by decide) hInMem hStrMem
  have hgetIn := get_eq_some_of_nodup w64 hwf hnodup "in" (u32_bound_short _ (by decide)) hInMem
  have hgetStr := get_eq_some_of_nodup w64 hwf hnodup "str" (u32_bound_short _ (by decide)) hStrMem
  have hgetIl := get_eq_none_of_not_mem w64 hwf "il" (u32_bound_short _ (by decide))
    (not_mem_of_perm_pair hperm (by decide) (by decide))
  have hgetIe := get_eq_none_of_not_mem w64 hwf "ie" (u32_bound_short _ (by decide))
    (not_mem_of_perm_pair hperm (by decide) (by decide))
  obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_two_of_eq w64 hwf hlen
  obtain ⟨idIdx, hidIdx, _, _, _⟩ := ingest_index_of_valueNaturalDigits w64 hInNat
  intro res hres
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call at hres
  rw [hparse, Std.bind_ok] at hres
  dsimp only [uncurry] at hres
  rw [hgetIn, Std.bind_ok, hgetIl, Std.bind_ok, hgetIe, Std.bind_ok] at hres
  simp only [core.option.Option.or, core.option.Option.is_some, Option.isSome, ↓reduceIte, Std.bind_ok] at hres
  rw [hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true, hidIdx, Std.bind_ok] at hres
  dsimp only at hres
  rw [hgetStr, Std.bind_ok] at hres
  obtain ⟨sSum, hsSum, hres2⟩ := bind_eq_ok hres
  dsimp only [lift] at hsSum
  rw [Std.bind_ok] at hsSum
  obtain ⟨r2, hr2, hsSum⟩ := bind_eq_ok hsSum
  obtain ⟨e, rfl⟩ := (ingest_exactly_name_str_spec w64 hwfInner).2 hbad r2 hr2
  have hsEq := Result.ok_injective hsSum
  rw [← hsEq] at hres2
  have hresEq := Result.ok_injective hres2
  rw [← hresEq]
  exact ⟨⟨e, rfl⟩, rfl⟩

/-- `Kernel.ingest.decode` rejects a `strVal` record whose `"strVal"` value is not a
JSON string item (e.g. a number, object, array, bool, or null). -/
theorem ingest_decode_rejects_strVal_non_string (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vIe vVal : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    {ieRaw : List Std.U8} {item : Kernel.json.Item}
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v ms)
    (hlen : ms.length = 2)
    (hIeMem : ("ie", vIe) ∈ ms)
    (hStrValMem : ("strVal", vVal) ∈ ms)
    (hIeNat : ValueNaturalDigits vIe ieRaw)
    (hitem : vVal.doc.items.val[vVal.index.val]? = some item)
    (hneStr : ∀ s e esc, item ≠ .String s e esc) :
    ∃ err, Kernel.ingest.decode doc line = .ok (.Err err, doc1) := by
  obtain ⟨hperm, hnodup⟩ := perm_two_of_mem_len_two hlen (by decide) hIeMem hStrValMem
  have hgetIe := get_eq_some_of_nodup w64 hwf hnodup "ie" (u32_bound_short _ (by decide)) hIeMem
  have hgetStrVal := get_eq_some_of_nodup w64 hwf hnodup "strVal" (u32_bound_short _ (by decide)) hStrValMem
  have hnone : ∀ k, k.toByteArray.size ≤ 64 → k ≠ "ie" → k ≠ "strVal" →
      Kernel.json.Value.get v (toStr k) = .ok none := fun k hk h1 h2 =>
    get_eq_none_of_not_mem w64 hwf k (u32_bound_short k hk) (not_mem_of_perm_pair hperm h1 h2)
  obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_two_of_eq w64 hwf hlen
  obtain ⟨idIdx, hidIdx, _, _, _⟩ := ingest_index_of_valueNaturalDigits w64 hIeNat
  obtain ⟨err, herr⟩ := json_value_as_str_rejects_non_string w64 hitem hneStr
  refine ⟨err, ?_⟩
  unfold Kernel.ingest.decode
    Kernel.ingest.decode.closure.Insts.CoreOpsFunctionFnTupleShared3StrOptionValue.call
  rw [hparse, Std.bind_ok]
  dsimp only [uncurry]
  rw [hnone "in" (by decide) (by decide) (by decide), Std.bind_ok,
    hnone "il" (by decide) (by decide) (by decide), Std.bind_ok,
    hgetIe, Std.bind_ok]
  simp only [core.option.Option.or, core.option.Option.is_some, Option.isSome,
    Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rw [hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true, hidIdx, Std.bind_ok]
  dsimp only
  split
  · contradiction
  · contradiction
  · unfold Kernel.ingest.expression
    rw [hnone "bvar" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "sort" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "const" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "app" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "lam" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "forallE" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "letE" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "proj" (by decide) (by decide) (by decide), Std.bind_ok,
      hnone "natVal" (by decide) (by decide) (by decide), Std.bind_ok,
      hgetStrVal, Std.bind_ok]
    dsimp only
    rw [herr, Std.bind_ok, Std.bind_ok]

/-! ## Section 2: `Other` Pass-Through and Unhandled `Other` Rejection -/

/-- `Kernel.parse.Input.commit_term` passes `ingest.Record.Other v` through untouched
as `Ok (some v)` with zero state mutation. -/
theorem parse_commit_term_other (self : Kernel.parse.Input) (v : Kernel.json.Value) :
    Kernel.parse.Input.commit_term self (.Other v) = .ok (.Ok (some v), self) :=
  rfl

private theorem ensure_reads_spec (self : Kernel.parse.Input) :
    (self.root = false → Kernel.parse.Input.ensure_reads self = .ok (.Ok ())) ∧
    (self.root = true → ∃ err, Kernel.parse.Input.ensure_reads self = .ok (.Err err)) := by
  constructor
  · intro hf
    unfold Kernel.parse.Input.ensure_reads
    rw [hf]
    rfl
  · intro ht
    obtain ⟨err, herr⟩ := error_diagnostic_from_toStr
      "an import root's kernel input reads no export" (u32_bound_short _ (by decide))
    refine ⟨err, ?_⟩
    unfold Kernel.parse.Input.ensure_reads
    rw [ht, ite_eq_left rfl, herr, Std.bind_ok]

/-- `Kernel.parse.Input.record` rejects any non-object `v` without mutating `self`
(whether `self.root` is true or false, and regardless of `self.clique`). -/
theorem parse_input_record_rejects_non_object (w64 : System.Platform.numBits = 64)
    (self : Kernel.parse.Input) {v : Kernel.json.Value} (hno : NonObjectWF v) :
    ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self) := by
  cases hroot : self.root with
  | true =>
    obtain ⟨err, herr⟩ := (ensure_reads_spec self).2 hroot
    refine ⟨err, ?_⟩
    unfold Kernel.parse.Input.record
    rw [herr, Std.bind_ok]
  | false =>
    have hok := (ensure_reads_spec self).1 hroot
    obtain ⟨err, herr⟩ := error_diagnostic_from_toStr
      "export record must be an object" (u32_bound_short _ (by decide))
    refine ⟨err, ?_⟩
    unfold Kernel.parse.Input.record
    rw [hok, Std.bind_ok, json_value_is_object_of_nonObject w64 hno, Std.bind_ok]
    rw [ite_eq_right Bool.false_ne_true, herr, Std.bind_ok]

/-- `Kernel.parse.Input.record` rejects any JSON object whose member count is not `1`
without mutating `self`. -/
theorem parse_input_record_rejects_len_ne_one (w64 : System.Platform.numBits = 64)
    (self : Kernel.parse.Input) {v : Kernel.json.Value}
    {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (hne1 : ms.length ≠ 1) :
    ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self) := by
  cases hroot : self.root with
  | true =>
    obtain ⟨err, herr⟩ := (ensure_reads_spec self).2 hroot
    refine ⟨err, ?_⟩
    unfold Kernel.parse.Input.record
    rw [herr, Std.bind_ok]
  | false =>
    have hok := (ensure_reads_spec self).1 hroot
    obtain ⟨vlen, hvlen, hne_true⟩ := len_ne_one_of_ne w64 hwf hne1
    obtain ⟨err, herr⟩ := error_diagnostic_from_toStr
      "record must contain exactly one constructor" (u32_bound_short _ (by decide))
    refine ⟨err, ?_⟩
    unfold Kernel.parse.Input.record
    rw [hok, Std.bind_ok, json_value_is_object_of_object w64 hwf, Std.bind_ok,
      ite_eq_left rfl, hvlen, Std.bind_ok, hne_true, ite_eq_left rfl, herr, Std.bind_ok]

private theorem record_loop_all_none
    (v : Kernel.json.Value) (self : Kernel.parse.Input)
    (xs : List (Str × Kernel.parse.Constant))
    (hnone : ∀ p ∈ xs, Kernel.json.Value.get v p.1 = .ok none) :
    Kernel.parse.Input.record_loop v ⟨xs⟩ self v.doc v.index = .ok (.inl self) := by
  induction xs with
  | nil =>
    rw [Kernel.parse.Input.record_loop.eq_def]
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok, uncurry]
  | cons hd tl ih =>
    cases hd with
    | mk key c =>
      have hget : Kernel.json.Value.get { v with doc := v.doc, index := v.index } key = .ok none :=
        hnone (key, c) List.mem_cons_self
      rw [Kernel.parse.Input.record_loop.eq_def]
      simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
        StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok, uncurry]
      rw [hget, Std.bind_ok]
      exact ih (fun p hp => hnone p (List.mem_cons_of_mem _ hp))

/-- Helper: single-key well-formed object `[(k, w)]` returns `none` on any key `k' ≠ k`. -/
private theorem single_key_get_none (w64 : System.Platform.numBits = 64)
    {v w : Kernel.json.Value} {k k' : String}
    (hwf : ObjectMembersWF v [(k, w)]) (hk' : k'.toByteArray.size ≤ 64) (hne : k' ≠ k) :
    Kernel.json.Value.get v (toStr k') = .ok none := by
  apply get_eq_none_of_not_mem w64 hwf k' (u32_bound_short k' hk')
  intro w' hmem
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  exact hne hmem.1

/-- `Kernel.parse.Input.record` concretely rejects any single-key `Other` object whose sole key
is not one of the six declaration tags (`inductive`, `quot`, `axiom`, `def`, `opaque`, `thm`)
when `self.clique = none`, without mutating `self`. -/
theorem parse_input_record_rejects_unhandled_other_no_clique (w64 : System.Platform.numBits = 64)
    (self : Kernel.parse.Input) (hclique : self.clique = none)
    {v w : Kernel.json.Value} {k : String}
    (hwf : ObjectMembersWF v [(k, w)])
    (hunhandled : k ∉ (["inductive", "quot", "axiom", "def", "opaque", "thm"] : List String)) :
    ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self) := by
  cases hroot : self.root with
  | true =>
    obtain ⟨err, herr⟩ := (ensure_reads_spec self).2 hroot
    refine ⟨err, ?_⟩
    unfold Kernel.parse.Input.record
    rw [herr, Std.bind_ok]
  | false =>
    have hok := (ensure_reads_spec self).1 hroot
    obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_one_of_eq w64 hwf rfl
    have hne : ∀ t, t ∈ (["inductive", "quot", "axiom", "def", "opaque", "thm"] : List String) →
        t ≠ k := by intro t ht heq; subst heq; exact hunhandled ht
    have hInd := single_key_get_none w64 hwf (by decide) (hne "inductive" (by simp))
    have hQuot := single_key_get_none w64 hwf (by decide) (hne "quot" (by simp))
    have hAx := single_key_get_none w64 hwf (by decide) (hne "axiom" (by simp))
    have hDef := single_key_get_none w64 hwf (by decide) (hne "def" (by simp))
    have hOpq := single_key_get_none w64 hwf (by decide) (hne "opaque" (by simp))
    have hThm := single_key_get_none w64 hwf (by decide) (hne "thm" (by simp))
    have hloop := record_loop_all_none v { self with clique := none }
      [(toStr "axiom", .Axiom), (toStr "def", .Definition),
       (toStr "opaque", .Opaque), (toStr "thm", .Theorem)]
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hAx
        · exact hDef
        · exact hOpq
        · exact hThm)
    obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "unknown record"
      (u32_bound_short _ (by decide))
    refine ⟨err, ?_⟩
    unfold Kernel.parse.Input.record
    rw [hok, Std.bind_ok]
    dsimp only
    rw [json_value_is_object_of_object w64 hwf, Std.bind_ok,
      ite_eq_left rfl, hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true,
      hclique]
    dsimp only
    rw [Std.bind_ok]
    dsimp only
    rw [hInd, Std.bind_ok]
    dsimp only
    rw [hQuot, Std.bind_ok]
    dsimp only
    unfold Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    dsimp only [Array.make]
    rw [Std.bind_ok, Array.from_val, hloop, Std.bind_ok]
    dsimp only
    rw [herr, Std.bind_ok]
    cases self with
    | mk _ _ _ _ _ _ =>
      simp only at hclique
      subst hclique
      rfl

/-- Normal-return rejection and zero-mutation theorem for `Kernel.parse.Input.record` on any
single-key unhandled `Other` object, for arbitrary `self` (including `self.root = true`,
`self.clique = none`, and `self.clique = some _`): whenever `record` returns `.ok (r, self')`,
`r = .Err _` and `self' = self`. Concrete return existence is proved separately for
`self.clique = none` (`parse_input_record_rejects_unhandled_other_no_clique`); when
`self.root = true`, `record` returns the `ensure_reads` error before reaching the clique
branch. With `self.root = false` and an open clique (`self.clique = some _`), the extracted
body indexes `clique.all[clique.defs.len()]` and `env.names()[next]` and formats the
diagnostic via `alloc.fmt.format`, so this theorem states partial correctness on `.ok` returns
rather than total return existence. -/
theorem parse_input_record_rejects_unhandled_other (w64 : System.Platform.numBits = 64)
    (self : Kernel.parse.Input)
    {v w : Kernel.json.Value} {k : String}
    (hwf : ObjectMembersWF v [(k, w)])
    (hunhandled : k ∉ (["inductive", "quot", "axiom", "def", "opaque", "thm"] : List String)) :
    ∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self := by
  cases hclique : self.clique with
  | none =>
    obtain ⟨err, herr⟩ := parse_input_record_rejects_unhandled_other_no_clique w64 self hclique hwf hunhandled
    intro r self' hres
    have heq := Result.ok_injective (hres.symm.trans herr)
    cases heq
    exact ⟨⟨err, rfl⟩, rfl⟩
  | some clique =>
    cases hroot : self.root with
    | true =>
      obtain ⟨err, herr⟩ := (ensure_reads_spec self).2 hroot
      intro r self' hres
      unfold Kernel.parse.Input.record at hres
      rw [herr, Std.bind_ok] at hres
      have heq := Result.ok_injective hres
      cases heq
      exact ⟨⟨err, rfl⟩, rfl⟩
    | false =>
      have hok := (ensure_reads_spec self).1 hroot
      obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_one_of_eq w64 hwf rfl
      have hneDef : "def" ≠ k := by intro h; subst h; exact hunhandled (by simp)
      have hDef := single_key_get_none w64 hwf (by decide) hneDef
      intro r self' hres
      unfold Kernel.parse.Input.record at hres
      rw [hok, Std.bind_ok] at hres
      dsimp only at hres
      rw [json_value_is_object_of_object w64 hwf, Std.bind_ok,
        ite_eq_left rfl, hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true,
        hclique] at hres
      dsimp only at hres
      obtain ⟨sSum, hsSum, hres2⟩ := bind_eq_ok hres
      rw [hDef, Std.bind_ok] at hsSum
      simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte] at hsSum
      obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
      obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
      dsimp only [lift] at hsSum
      rw [Std.bind_ok] at hsSum
      obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
      obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
      obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
      obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
      obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
      obtain ⟨e, _, hsSum⟩ := bind_eq_ok hsSum
      have hsEq := Result.ok_injective hsSum
      rw [← hsEq] at hres2
      have hfinal := Result.ok_injective hres2
      cases hfinal
      exact ⟨⟨e, rfl⟩, rfl⟩

/-- `Kernel.parse.metadata` rejects any non-`Other` record (`Name`, `Level`, `Expr`). -/
theorem parse_metadata_rejects_non_other
    {rec : Kernel.ingest.Record} (hno : ∀ v, rec ≠ .Other v) :
    ∃ err, Kernel.parse.metadata rec = .ok (.Err err) := by
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr
    "initial record must contain only metadata" (u32_bound_short _ (by decide))
  refine ⟨err, ?_⟩
  unfold Kernel.parse.metadata
  cases rec with
  | Other v => exact absurd rfl (hno v)
  | Name _ _ _ | Level _ _ | Expr _ _ =>
    dsimp only
    rw [herr, Std.bind_ok]

/-- `Kernel.parse.metadata` rejects `Other v` when `v` is not a JSON object. -/
theorem parse_metadata_rejects_non_object (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} (hno : NonObjectWF v) :
    ∃ err, Kernel.parse.metadata (.Other v) = .ok (.Err err) := by
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr
    "initial record must contain only metadata" (u32_bound_short _ (by decide))
  refine ⟨err, ?_⟩
  unfold Kernel.parse.metadata
  dsimp only
  rw [json_value_is_object_of_nonObject w64 hno, Std.bind_ok,
    ite_eq_right Bool.false_ne_true, herr, Std.bind_ok]

/-- `Kernel.parse.metadata` rejects `Other v` when `v` is a JSON object with `len ≠ 1`. -/
theorem parse_metadata_rejects_len_ne_one (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {ms : List (String × Kernel.json.Value)}
    (hwf : ObjectMembersWF v ms) (hne1 : ms.length ≠ 1) :
    ∃ err, Kernel.parse.metadata (.Other v) = .ok (.Err err) := by
  obtain ⟨vlen, hvlen, hne_true⟩ := len_ne_one_of_ne w64 hwf hne1
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr
    "initial record must contain only metadata" (u32_bound_short _ (by decide))
  refine ⟨err, ?_⟩
  unfold Kernel.parse.metadata
  dsimp only
  rw [json_value_is_object_of_object w64 hwf, Std.bind_ok, ite_eq_left rfl,
    hvlen, Std.bind_ok, hne_true, ite_eq_left rfl, herr, Std.bind_ok]

/-- Normal-return rejection for `Kernel.parse.metadata` on any single-key `Other` object whose
sole key is not `"meta"`: every `.ok r` return is `.Err _` (the missing-field diagnostic is
formatted via `alloc.fmt.format`). -/
theorem parse_metadata_rejects_non_meta_other (w64 : System.Platform.numBits = 64)
    {v w : Kernel.json.Value} {k : String}
    (hwf : ObjectMembersWF v [(k, w)]) (hne : k ≠ "meta") :
    ∀ r, Kernel.parse.metadata (.Other v) = .ok r → ∃ err, r = .Err err := by
  obtain ⟨vlen, hvlen, hne_false⟩ := len_ne_one_of_eq w64 hwf rfl
  have hMeta := single_key_get_none w64 hwf (by decide) (Ne.symm hne)
  intro r hr
  unfold Kernel.parse.metadata at hr
  dsimp only at hr
  rw [json_value_is_object_of_object w64 hwf, Std.bind_ok, ite_eq_left rfl,
    hvlen, Std.bind_ok, hne_false, ite_eq_right Bool.false_ne_true] at hr
  obtain ⟨r0, hr0, hr⟩ := bind_eq_ok hr
  obtain ⟨e, rfl⟩ := json_value_field_of_get_none hMeta r0 hr0
  exact ⟨e, (Result.ok_injective hr).symm⟩

/-! ## Section 3: Record-Level Controls (Given Parse Success and Document Invariants)

Each control below assumes `Kernel.json.Document.parse` succeeded with the stated
`ObjectMembersWF` / `NonObjectWF` witness; raw-line scanning and line-number guards are outside
these statements (obligations of the document-parser and framing layers). Where an error branch
calls `alloc.fmt.format` (or indexes an open clique in `parse.Input.record`), the conjunct states
normal-return rejection (`∀ r, ... = .ok r → ∃ err, r = .Err err`); concrete `.ok (.Err _, _)`
existence is stated wherever the path does not invoke `alloc.fmt.format` (including
`parse.Input.record` at `self.clique = none`). -/

/-- Control (given parse success and `ObjectMembersWF`): a single-key `"str"` object (missing
`"in"`) decodes to `Other v`, passes through `commit_term` unchanged, returns `.Err` without
mutating `self` on any `.ok` return from `parse.Input.record` (concretely when
`self.clique = none`), and returns `.Err` on any `.ok` return from `parse.metadata`. -/
theorem control_missing_in_name_str (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vPayload : Kernel.json.Value} (self : Kernel.parse.Input)
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v [("str", vPayload)]) :
    Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1) ∧
    Kernel.parse.Input.commit_term self (.Other v) = .ok (.Ok (some v), self) ∧
    (∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self) ∧
    (self.clique = none → ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) ∧
    (∀ r, Kernel.parse.metadata (.Other v) = .ok r → ∃ err, r = .Err err) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact ingest_decode_other_of_no_index_key w64 hparse hwf
      (by intro w h; simp at h) (by intro w h; simp at h) (by intro w h; simp at h)
  · exact parse_input_record_rejects_unhandled_other w64 self hwf (by decide)
  · intro hcl
    exact parse_input_record_rejects_unhandled_other_no_clique w64 self hcl hwf (by decide)
  · exact parse_metadata_rejects_non_meta_other w64 hwf (by decide)

/-- Control (given parse success and `ObjectMembersWF`): a single-key `"strVal"` object
(missing `"ie"`) decodes to `Other v`, passes through `commit_term` unchanged, returns `.Err`
without mutating `self` on any `.ok` return from `parse.Input.record` (concretely when
`self.clique = none`), and returns `.Err` on any `.ok` return from `parse.metadata`. -/
theorem control_missing_ie_strVal (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vPayload : Kernel.json.Value} (self : Kernel.parse.Input)
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v [("strVal", vPayload)]) :
    Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1) ∧
    Kernel.parse.Input.commit_term self (.Other v) = .ok (.Ok (some v), self) ∧
    (∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self) ∧
    (self.clique = none → ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) ∧
    (∀ r, Kernel.parse.metadata (.Other v) = .ok r → ∃ err, r = .Err err) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact ingest_decode_other_of_no_index_key w64 hparse hwf
      (by intro w h; simp at h) (by intro w h; simp at h) (by intro w h; simp at h)
  · exact parse_input_record_rejects_unhandled_other w64 self hwf (by decide)
  · intro hcl
    exact parse_input_record_rejects_unhandled_other_no_clique w64 self hcl hwf (by decide)
  · exact parse_metadata_rejects_non_meta_other w64 hwf (by decide)

/-- Control (given parse success and `ObjectMembersWF`): an unrelated single-key `"foo"` object
decodes to `Other v`, passes through `commit_term` unchanged, returns `.Err` without mutating
`self` on any `.ok` return from `parse.Input.record` (concretely when `self.clique = none`),
and returns `.Err` on any `.ok` return from `parse.metadata`. -/
theorem control_unrelated_other_single_key (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vPayload : Kernel.json.Value} (self : Kernel.parse.Input)
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v [("foo", vPayload)]) :
    Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1) ∧
    Kernel.parse.Input.commit_term self (.Other v) = .ok (.Ok (some v), self) ∧
    (∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self) ∧
    (self.clique = none → ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) ∧
    (∀ r, Kernel.parse.metadata (.Other v) = .ok r → ∃ err, r = .Err err) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact ingest_decode_other_of_no_index_key w64 hparse hwf
      (by intro w h; simp at h) (by intro w h; simp at h) (by intro w h; simp at h)
  · exact parse_input_record_rejects_unhandled_other w64 self hwf (by decide)
  · intro hcl
    exact parse_input_record_rejects_unhandled_other_no_clique w64 self hcl hwf (by decide)
  · exact parse_metadata_rejects_non_meta_other w64 hwf (by decide)

/-- Control (given parse success and `ObjectMembersWF`): an unrelated two-key `"foo"`/`"bar"`
object decodes to `Other v`, passes through `commit_term` unchanged, and concretely returns
`.ok (.Err _, self)` from `parse.Input.record` and `.ok (.Err _)` from `parse.metadata`. -/
theorem control_unrelated_other_multi_key (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v v1 v2 : Kernel.json.Value} (self : Kernel.parse.Input)
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v [("foo", v1), ("bar", v2)]) :
    Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1) ∧
    Kernel.parse.Input.commit_term self (.Other v) = .ok (.Ok (some v), self) ∧
    (∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) ∧
    (∃ err, Kernel.parse.metadata (.Other v) = .ok (.Err err)) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · exact ingest_decode_other_of_no_index_key w64 hparse hwf
      (by intro w h; simp at h) (by intro w h; simp at h) (by intro w h; simp at h)
  · exact parse_input_record_rejects_len_ne_one w64 self hwf (by simp)
  · exact parse_metadata_rejects_len_ne_one w64 hwf (by simp)

/-- Control (given parse success and `NonObjectWF`): any non-object JSON value decodes to
`Other v`, passes through `commit_term` unchanged, and concretely returns `.ok (.Err _, self)`
from `parse.Input.record` and `.ok (.Err _)` from `parse.metadata`. -/
theorem control_non_object_other (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v : Kernel.json.Value} (self : Kernel.parse.Input)
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hno : NonObjectWF v) :
    Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1) ∧
    Kernel.parse.Input.commit_term self (.Other v) = .ok (.Ok (some v), self) ∧
    (∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) ∧
    (∃ err, Kernel.parse.metadata (.Other v) = .ok (.Err err)) := by
  exact ⟨ingest_decode_other_of_non_object w64 hparse hno, rfl,
    parse_input_record_rejects_non_object w64 self hno,
    parse_metadata_rejects_non_object w64 hno⟩

/-- Control (given parse success and `ObjectMembersWF`): a single-key `"meta"` object decodes
to `Other v`, passes through `commit_term` unchanged, and returns `.Err` without mutating `self`
on any `.ok` return from `parse.Input.record` (concretely when `self.clique = none`). Note:
this tests `parse.Input.record` directly and does not model the caller's line-number guard. -/
theorem control_meta_rejected_by_input_record (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str}
    {v vMeta : Kernel.json.Value} (self : Kernel.parse.Input)
    (hparse : Kernel.json.Document.parse doc line = .ok (.Ok v, doc1))
    (hwf : ObjectMembersWF v [("meta", vMeta)]) :
    Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1) ∧
    Kernel.parse.Input.commit_term self (.Other v) = .ok (.Ok (some v), self) ∧
    (∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self) ∧
    (self.clique = none → ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · exact ingest_decode_other_of_no_index_key w64 hparse hwf
      (by intro w h; simp at h) (by intro w h; simp at h) (by intro w h; simp at h)
  · exact parse_input_record_rejects_unhandled_other w64 self hwf (by decide)
  · intro hcl
    exact parse_input_record_rejects_unhandled_other_no_clique w64 self hcl hwf (by decide)

end LeapRefinement.Reader
