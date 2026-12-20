module

public import LeapRefinement.Reader.ExactNameStr

/-! # UTF-8 of a string name record and scanning an unescaped span -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std

def decimalChars (ds : List Std.U8) : List Char := ds.map fun b => Char.ofNat b.val

theorem decimal_bytes {ds : List Std.U8} (digits : ∀ b ∈ ds, 48 ≤ b.val ∧ b.val ≤ 57) :
    bytesOfChars (decimalChars ds) = ds := by
  induction ds with
  | nil => rfl
  | cons b bs ih =>
    have small := (digits b (by simp)).2
    have eq : (Char.ofNat b.val).toNat = b.val := by
      rw [Char.toNat_ofNat, ite_eq_left (by unfold Nat.isValidChar; omega)]
    change bytesOfChars (Char.ofNat b.val :: decimalChars bs) = _
    rw [bytesOfChars_cons, ih (fun x hx => digits x (List.mem_cons_of_mem _ hx)),
      bytesOfChars_ascii (by omega)]
    exact congrArg (fun x => x :: bs) (UScalar.eq_of_val_eq eq)

def textChars (ds ps : List Std.U8) (cs : List Char) : List Char :=
  "{\"in\":".toList ++ decimalChars ds ++ ",\"str\":{\"pre\":".toList ++ decimalChars ps ++
    ",\"str\":\"".toList ++ cs ++ "\"}}".toList

/-- Only the isolated line needs a UTF-8 witness. The component may have multibyte characters. -/
theorem text_utf8 {line : Slice Std.U8} {ds ps raw : List Std.U8} {cs : List Char}
    {id rawPre : Std.U64} (layout : line.val = record ds ps raw)
    (first : Field line.val 6 ds id) (second : Field line.val (20 + ds.length) ps rawPre)
    (bytes : raw = bytesOfChars cs) :
    line.val = bytesOfChars (textChars ds ps cs) ∧ core.str.converts.from_utf8 line = .ok (.Ok line) := by
  have eq : line.val = bytesOfChars (textChars ds ps cs) := by
    rw [layout, bytes]
    simp only [textChars, bytesOfChars_append, decimal_bytes first.1.1.2.1,
      decimal_bytes second.1.1.2.1, record, List.append_assoc]
    rfl
  exact ⟨eq, by simp [core.str.converts.from_utf8, eq, utf8Error_bytesOfChars]⟩

theorem record_length (ds ps raw : List Std.U8) :
    (record ds ps raw).length = 31 + (ds.length + ps.length) + raw.length := by
  simp only [record, List.length_append, List.length_singleton]
  change 6 + ds.length + 14 + ps.length + 7 + 1 + raw.length + 1 + 2 = _
  omega

/-- The scan starts at an opening quote. Stored offsets exclude both quotes. -/
def QuotedAt (line : Slice Std.U8) (atByte : Nat) (body : List Char) : Prop :=
  ∃ (c : Std.Usize) (s e : Std.U32) (next : Std.Usize),
    c.val = atByte ∧ line.val[c.val]? = some 34#u8 ∧
    Kernel.json.string line c = .ok (.Ok (s, e, false), next) ∧
    s.val = atByte + 1 ∧ e.val = atByte + 1 + (bytesOfChars body).length ∧
    next.val = e.val + 1 ∧ ScannedStringAt line (.String s e false) body

theorem quoted_at {line : Slice Std.U8} (small : line.val.length < U32.max)
    (before body after : List Char)
    (split : line.val = bytesOfChars (before ++ ('"' :: body ++ '"' :: after)))
    (plain : ∀ ch ∈ body, PlainChar ch) : QuotedAt line (bytesOfChars before).length body := by
  have pieces := split
  rw [bytesOfChars_append, List.cons_append, bytesOfChars_cons,
    show bytesOfChars ['"'] = [34#u8] from rfl, List.singleton_append] at pieces
  have atQuote : line.val[(bytesOfChars before).length]? = some 34#u8 := by
    rw [pieces, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  have lt := (List.getElem?_eq_some_iff.mp atQuote).choose
  let c : Std.Usize := UScalar.ofNatCore (bytesOfChars before).length
    (Nat.lt_trans lt line.len.hBounds)
  have offset : c.val = (bytesOfChars before).length := by simp [c]
  have rel := (jsonStringBodyRel_unescaped_iff body body).mpr ⟨rfl, plain⟩
  obtain ⟨s, e, next, hs, he, hn, _, _, scan⟩ :=
    json_string_of_bodyRel line c small.le rel after
      (by rw [offset, split, bytesOfChars_append, List.drop_left])
  rw [offset] at hs he hn
  refine ⟨c, s, e, next, offset, by rw [offset]; exact atQuote, scan, hs, he, by omega,
    s, e, false, before ++ ['"'], body, '"' :: after, rfl, ?_, ?_, ?_, rel⟩
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using split
  · rw [bytesOfChars_append, List.length_append, hs]
    rfl
  · rw [bytesOfChars_append, bytesOfChars_append, List.length_append, List.length_append, he]
    rfl

end LeapRefinement.Reader.NameStr
