module

public import LeapRefinement.Reader.ExactNameStr

/-! # Inverting the name family of the extracted fast reader -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std Kernel Kernel.ingest Leap.Refinement.Fixpoint

/-- The first key byte after the opening literal, ID digits, comma and quote.
It distinguishes the two name forms on a successful name-family call. -/
def keyByte (rest : Slice Std.U8) : Option Std.U8 :=
  ((rest.val.drop 6).dropWhile (fun b => decide (48 ≤ b.val ∧ b.val ≤ 57)))[2]?

private theorem drop_digits (ds xs : List Std.U8)
    (digits : ∀ b ∈ ds, 48 ≤ b.val ∧ b.val ≤ 57)
    (stop : ∀ b, xs.head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57)) :
    (ds ++ xs).dropWhile (fun b => decide (48 ≤ b.val ∧ b.val ≤ 57)) = xs := by
  induction ds with
  | nil =>
    cases xs with
    | nil => rfl
    | cons b bs => simp [stop b rfl]
  | cons b ds ih =>
    rw [List.cons_append, List.dropWhile_cons, ite_eq_left (decide_eq_true (digits b (by simp)))]
    exact ih fun a ha => digits a (List.mem_cons_of_mem _ ha)

private theorem marker {rest : Slice Std.U8} {c c1 c2 : Exact} {id : Std.U64}
    (init : Exact.new rest = .ok c) (lit : c.literal start = .ok (some (), c1))
    (num : c1.natural = .ok (some id, c2)) :
    keyByte rest = c2.rest.val[2]? := by
  cases Result.ok_injective init
  obtain ⟨ds, eq, canon, _, _, _, _, stop⟩ := exact_natural_spec num
  have cut : rest.val.drop 6 = c1.rest.val := (exact_literal_hit lit).2.symm
  rw [keyByte, cut, eq, drop_digits ds _ canon.2.1 stop]

private theorem view {self seen : parse.Input} {part : Str}
    (hit : parse.views.Input.read_name_part self part = .ok seen) :
    seen.names = self.names ∧ seen.env = self.env := by
  rw [parse.views.Input.read_name_part] at hit
  obtain ⟨_, _, h⟩ := bind_eq_ok hit
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b <;> cases Result.ok_injective h <;> exact ⟨rfl, rfl⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl⟩

/-- A successful name-family call either has the numeric marker or exposes the
string cursor steps, original-map checks and precise returned state. -/
theorem invert
    (self : parse.Input) (rest tail : Slice Std.U8) (hints more : Bool)
    (buf buf' : String) (out : parse.Input)
    (i : rest.val[2]? = some 105#u8) (n : rest.val[3]? = some 110#u8)
    (hit : self.fast_line_other rest hints buf = .ok (some (tail, more), out, buf')) :
    keyByte rest = some 110#u8 ∨
    (keyByte rest = some 115#u8 ∧
      ∃ (c c1 c2 c3 c4 c5 c6 c7 c8 : Exact) (id rawPre : Std.U64) (pre : Std.U32)
        (part : Str) (seen : parse.Input) (n : Std.U32) (env' : env.Environment) (im : parse.IndexMap),
        Exact.new rest = .ok c ∧
        c.literal start = .ok (some (), c1) ∧
        c1.natural = .ok (some id, c2) ∧
        c2.literal beforePre = .ok (some (), c3) ∧
        c3.natural = .ok (some rawPre, c4) ∧
        self.names.next rawPre = .ok (some pre) ∧
        c4.literal beforeStr = .ok (some (), c5) ∧
        c5.plain_string = .ok (some part, c6) ∧
        c6.literal close = .ok (some (), c7) ∧
        c7.end_of_line rest.len = .ok (some more, c8) ∧
        self.names.fresh id = .ok (some ()) ∧
        parse.views.Input.read_name_part self part = .ok seen ∧
        seen.names = self.names ∧ seen.env = self.env ∧
        seen.env.str_name_in pre part buf hints = .ok (n, env', buf') ∧
        seen.names.push_fresh n = .ok im ∧
        c8.remaining = .ok tail ∧ tail = c8.rest ∧
        out = { seen with env := env', names := im }) := by
  rw [parse.Input.fast_line_other] at hit
  obtain ⟨c, init, h⟩ := bind_eq_ok hit
  obtain ⟨tag, tagEq, h⟩ := bind_eq_ok h
  have two : tag = some 105#u8 := (Result.ok_injective tagEq).symm.trans i
  subst tag
  obtain ⟨o, oEq, h⟩ := bind_eq_ok h
  have three : o = some 110#u8 := (Result.ok_injective oEq).symm.trans n
  subst o
  obtain ⟨b, bEq, h⟩ := bind_eq_ok h
  have noE : b = false := (Result.ok_injective bEq).symm
  subst b
  obtain ⟨o, oEq, h⟩ := bind_eq_ok h
  have three : o = some 110#u8 := (Result.ok_injective oEq).symm.trans n
  subst o
  obtain ⟨b, bEq, h⟩ := bind_eq_ok h
  have noL : b = false := (Result.ok_injective bEq).symm
  subst b
  obtain ⟨o, oEq, h⟩ := bind_eq_ok h
  have three : o = some 110#u8 := (Result.ok_injective oEq).symm.trans n
  subst o
  obtain ⟨b, bEq, h⟩ := bind_eq_ok h
  have yesN : b = true := (Result.ok_injective bEq).symm
  subst b
  obtain ⟨s, lit, h⟩ := bind_eq_ok h
  have same : s = start := (Result.ok_injective lit).symm
  subst s
  obtain ⟨⟨opt, c1⟩, read, h⟩ := bind_eq_ok h
  rcases opt with _ | ⟨⟩
  · cases Result.ok_injective h
  obtain ⟨⟨opt, c2⟩, num, h⟩ := bind_eq_ok h
  rcases opt with _ | id
  · cases Result.ok_injective h
  have key := marker init read num
  obtain ⟨s, lit, h⟩ := bind_eq_ok h
  have same : s = beforePre := (Result.ok_injective lit).symm
  subst s
  obtain ⟨⟨opt, c3⟩, preLit, h⟩ := bind_eq_ok h
  rcases opt with _ | ⟨⟩
  · left
    obtain ⟨s, lit, h⟩ := bind_eq_ok h
    obtain ⟨⟨opt, c4⟩, numLit, h⟩ := bind_eq_ok h
    rcases opt with _ | ⟨⟩
    · cases Result.ok_injective h
    cases (exact_literal_miss preLit).1
    rw [key, (exact_literal_hit numLit).1, ← Result.ok_injective lit]
    rfl
  right
  refine ⟨by rw [key, (exact_literal_hit preLit).1]; rfl, ?_⟩
  obtain ⟨⟨opt, c4⟩, preNum, h⟩ := bind_eq_ok h
  rcases opt with _ | rawPre
  · cases Result.ok_injective h
  obtain ⟨opt, next, h⟩ := bind_eq_ok h
  rcases opt with _ | pre
  · cases Result.ok_injective h
  obtain ⟨s, lit, h⟩ := bind_eq_ok h
  have same : s = beforeStr := (Result.ok_injective lit).symm
  subst s
  obtain ⟨⟨opt, c5⟩, strLit, h⟩ := bind_eq_ok h
  rcases opt with _ | ⟨⟩
  · cases Result.ok_injective h
  obtain ⟨⟨opt, c6⟩, str, h⟩ := bind_eq_ok h
  rcases opt with _ | part
  · cases Result.ok_injective h
  obtain ⟨s, lit, h⟩ := bind_eq_ok h
  have same : s = close := (Result.ok_injective lit).symm
  subst s
  obtain ⟨⟨opt, c7⟩, braces, h⟩ := bind_eq_ok h
  rcases opt with _ | ⟨⟩
  · cases Result.ok_injective h
  obtain ⟨⟨opt, c8⟩, finish, h⟩ := bind_eq_ok h
  rcases opt with _ | flag
  · cases Result.ok_injective h
  obtain ⟨opt, fresh, h⟩ := bind_eq_ok h
  rcases opt with _ | ⟨⟩
  · cases Result.ok_injective h
  obtain ⟨seen, seenEq, h⟩ := bind_eq_ok h
  obtain ⟨⟨idx, env', buf1⟩, intern, h⟩ := bind_eq_ok h
  obtain ⟨im, push, h⟩ := bind_eq_ok h
  obtain ⟨remaining, remEq, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have same := view seenEq
  exact ⟨c, c1, c2, c3, c4, c5, c6, c7, c8, id, rawPre, pre, part, seen, idx, env', im,
    init, read, num, preLit, preNum, next, strLit, str, braces, finish, fresh, seenEq, same.1,
    same.2, intern, push, remEq, (Result.ok_injective remEq).symm, rfl⟩

end LeapRefinement.Reader.NameStr
