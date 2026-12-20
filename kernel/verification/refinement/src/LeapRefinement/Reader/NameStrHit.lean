module

public import LeapRefinement.Reader.NameStrInvert
public import LeapRefinement.Reader.NameStrDecode

/-! # General decoding and lookup for a fast string name hit -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std Kernel Kernel.ingest Leap.Refinement.Fixpoint

private theorem next_get {m : parse.IndexMap} {raw : Std.U64} {pre : Std.U32}
    (hit : m.next raw = .ok (some pre)) : m.get (.Small raw) = .ok (some pre) := by
  rw [parse.IndexMap.next] at hit
  obtain ⟨r, conv, h⟩ := bind_eq_ok hit
  cases r with
  | Err _ =>
    simp only [core.result.Result.ok, Std.bind_ok] at h
    cases Result.ok_injective h
  | Ok i =>
    simp only [core.result.Result.ok, Std.bind_ok, lift] at h
    simp only [parse.IndexMap.get, conv, Std.bind_ok, lift]
    by_cases small : i < m.identity
    · rw [ite_eq_left small] at h ⊢
      exact h
    rw [ite_eq_right small] at h ⊢
    obtain ⟨o, read, copied⟩ := bind_eq_ok h
    have eq : o = some pre := Result.ok_injective copied
    subst o
    rw [read, Std.bind_ok]

/-- Every fast prefix lookup gives the same handle through both general
lookups on the original input, including a remapped dense entry. -/
theorem lookup (self : parse.Input) (rawPre : Std.U64) (pre : Std.U32)
    (hit : self.names.next rawPre = .ok (some pre)) :
    self.names.get (.Small rawPre) = .ok (some pre) ∧
    self.name_index (.Small rawPre) = .ok (.Ok pre) := by
  have get := next_get hit
  refine ⟨get, ?_⟩
  rw [parse.Input.name_index, get, Std.bind_ok]
  rfl

/-- A string name hit isolates a bounded line that the general reader decodes
from every prior document. The decoded prefix is the raw index, and the fast
interner uses its resolved handle. Freshness is the extracted map test. -/
theorem decode (w64 : System.Platform.numBits = 64)
    (self : parse.Input) (rest tail : Slice Std.U8) (hints more : Bool)
    (buf buf' : String) (out : parse.Input)
    (i : rest.val[2]? = some 105#u8) (n : rest.val[3]? = some 110#u8)
    (key : keyByte rest = some 115#u8)
    (hit : self.fast_line_other rest hints buf = .ok (some (tail, more), out, buf')) :
    ∃ (line : Slice Std.U8) (id rawPre : Std.U64) (pre : Std.U32)
      (part : Str) (seen : parse.Input) (n : Std.U32) (env' : env.Environment) (im : parse.IndexMap),
      FirstLine rest line more tail ∧
      core.str.converts.from_utf8 line = .ok (.Ok line) ∧
      self.names.next rawPre = .ok (some pre) ∧
      self.names.get (.Small rawPre) = .ok (some pre) ∧
      self.name_index (.Small rawPre) = .ok (.Ok pre) ∧
      self.names.fresh id = .ok (some ()) ∧
      parse.views.Input.read_name_part self part = .ok seen ∧
      seen.names = self.names ∧ seen.env = self.env ∧
      seen.env.str_name_in pre part buf hints = .ok (n, env', buf') ∧
      seen.names.push_fresh n = .ok im ∧ out = { seen with env := env', names := im } ∧
      ∀ doc : json.Document, ∃ d : json.Document,
        doc.parse line = .ok (.Ok ⟨line, d, 8#u32⟩, d) ∧
        ingest.decode doc line = .ok (.Ok (.Name (.Small id) (.Small rawPre) (.Str part)), d) := by
  rcases invert self rest tail hints more buf buf' out i n hit with numeric | ⟨_, chain⟩
  · exact False.elim ((by decide : (110#u8 : Std.U8) ≠ 115#u8)
      (Option.some.inj (numeric.symm.trans key)))
  obtain ⟨c, c1, c2, c3, c4, c5, c6, c7, c8, id, rawPre, pre, part, seen, idx, env', im,
    init, read, num, preLit, preNum, next, strLit, str, braces, finish, fresh, seenEq,
    names, envEq, intern, push, _, tailEq, outEq⟩ := chain
  obtain ⟨line, ds, ps, cs, first, layout, _, fieldId, fieldPre, plain, bytes, _⟩ :=
    exact_name_str_spec init read num preLit preNum strLit str braces finish
  obtain ⟨get, index⟩ := lookup self rawPre pre next
  have small : line.val.length < U32.max := by
    obtain ⟨_, _, _, _, _, bound, _⟩ := first
    exact bound
  refine ⟨line, id, rawPre, pre, part, seen, idx, env', im, tailEq.symm ▸ first,
    (text_utf8 layout fieldId fieldPre bytes).2, next, get, index, fresh, seenEq,
    names, envEq, intern, push, outEq, ?_⟩
  intro doc
  exact (decode_record w64 doc small layout fieldId fieldPre bytes plain).2

end LeapRefinement.Reader.NameStr
