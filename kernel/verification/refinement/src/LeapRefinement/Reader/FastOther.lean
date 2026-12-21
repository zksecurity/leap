module

public import LeapRefinement.Reader.FastFrame

/-! # Publication through checked decimal identifiers -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Fast

open Aeneas Aeneas.Std Kernel Counter Leap.Refinement.Fixpoint

private def OtherPost (s : parse.Input) (buf : String) (o : Reply) (t : parse.Input)
    (buf' : String) : Prop :=
  match o with
  | none => t = s ∧ buf' = buf
  | some _ => One ViaFresh s t

-- A failed required read exits with the original input and scratch.
local macro "other_miss " h:ident : tactic => `(tactic| (
  cases Result.ok_injective $h
  exact ⟨rfl, rfl⟩))

local macro "cursor_step " h:ident : tactic => `(tactic| (
  replace $h := bind_eq_ok $h; rcases ($h) with ⟨⟨opt, _⟩, _, $h⟩
  rcases opt with _ | _
  · other_miss $h))

local macro "literal_step " h:ident : tactic => `(tactic| (
  replace $h := bind_eq_ok $h; rcases ($h) with ⟨_, _, $h⟩
  cursor_step $h))

local macro "option_step " h:ident : tactic => `(tactic| (
  replace $h := bind_eq_ok $h; rcases ($h) with ⟨opt, _, $h⟩
  rcases opt with _ | _
  · other_miss $h))

-- An operand consists of a key literal, a decimal and a map lookup.
local macro "operand_step " h:ident : tactic => `(tactic| (
  literal_step $h
  cursor_step $h
  option_step $h))

-- Close the record, check the line boundary and retain the fresh equation.
local macro "close_record " h:ident fresh:ident : tactic => `(tactic| (
  literal_step $h
  cursor_step $h
  replace $h := bind_eq_ok $h; rcases ($h) with ⟨opt, $fresh, $h⟩
  rcases opt with _ | ⟨⟩
  · other_miss $h))

local macro "expr_push " h:ident num:ident fresh:ident : tactic => `(tactic| (
  replace $h := bind_eq_ok $h; rcases ($h) with ⟨_, push, $h⟩
  replace $h := bind_eq_ok $h; rcases ($h) with ⟨_, _, $h⟩
  cases Result.ok_injective $h
  exact Or.inl ⟨⟨_, _, _, _, $num, $fresh, push⟩, rfl, rfl⟩))

variable {s : parse.Input} {bytes : Bytes} {hints : Bool} {buf buf' : String}
  {o : Reply} {t : parse.Input}

private theorem bound (tag : bytes.val[2]? = some 98#u8)
    (h : s.fast_line_other bytes hints buf = .ok (o, t, buf')) :
    OtherPost s buf o t buf' := by
  rw [parse.Input.fast_line_other] at h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨start, hs, h⟩
  have two : start = some 98#u8 := (Result.ok_injective hs).symm.trans tag
  subst start
  literal_step h
  cursor_step h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  option_step h
  literal_step h
  replace h := bind_eq_ok h; rcases h with ⟨⟨id, _⟩, num, h⟩
  rcases id with _ | key
  · other_miss h
  close_record h fresh
  replace h := bind_eq_ok h; rcases h with ⟨⟨_, _⟩, _, h⟩
  cases rec : s.recording_deps
  · rw [rec] at h
    expr_push h num fresh
  rw [rec] at h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  expr_push h num fresh

private theorem constant (tag : bytes.val[2]? = some 99#u8)
    (h : s.fast_line_other bytes hints buf = .ok (o, t, buf')) :
    OtherPost s buf o t buf' := by
  rw [parse.Input.fast_line_other] at h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨start, hs, h⟩
  have two : start = some 99#u8 := (Result.ok_injective hs).symm.trans tag
  subst start
  operand_step h
  literal_step h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨⟨closed, _⟩, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨r, hr, h⟩
  -- The level loop can exit early, before the expression identifier is read.
  rcases r with ⟨_, _, _, _⟩ | early
  case inr =>
    rcases closed with _ | ⟨⟩
    case some => cases Result.ok_injective hr
    replace hr := bind_eq_ok hr; rcases hr with ⟨r, loop, hr⟩
    rcases r with ⟨reply, state⟩ | _
    · obtain ⟨rfl, rfl⟩ := spill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reply state loop
      cases Result.ok_injective hr
      other_miss h
    · cases Result.ok_injective hr
  literal_step h
  replace h := bind_eq_ok h; rcases h with ⟨⟨id, _⟩, num, h⟩
  rcases id with _ | key
  · other_miss h
  close_record h fresh
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨⟨_, _⟩, _, h⟩
  cases rec : s.recording_deps
  · rw [rec] at h
    expr_push h num fresh
  rw [rec] at h
  replace h := bind_eq_ok h; rcases h with ⟨present, _, h⟩
  cases present
  · expr_push h num fresh
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  expr_push h num fresh

private theorem names (tag : bytes.val[2]? = some 105#u8) (kind : bytes.val[3]? = some 110#u8)
    (h : s.fast_line_other bytes hints buf = .ok (o, t, buf')) :
    OtherPost s buf o t buf' := by
  rw [parse.Input.fast_line_other] at h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨start, hs, h⟩
  have two : start = some 105#u8 := (Result.ok_injective hs).symm.trans tag
  subst start
  replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
  have three : x = some 110#u8 := (Result.ok_injective hx).symm.trans kind
  subst x
  replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
  have test : b = false := (Result.ok_injective hb).symm
  subst b
  replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
  have three : x = some 110#u8 := (Result.ok_injective hx).symm.trans kind
  subst x
  replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
  have test : b = false := (Result.ok_injective hb).symm
  subst b
  replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
  have three : x = some 110#u8 := (Result.ok_injective hx).symm.trans kind
  subst x
  replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
  have test : b = true := (Result.ok_injective hb).symm
  subst b
  literal_step h
  replace h := bind_eq_ok h; rcases h with ⟨⟨id, _⟩, num, h⟩
  rcases id with _ | key
  · other_miss h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨⟨str, _⟩, _, h⟩
  rcases str with _ | ⟨⟩
  · literal_step h
    cursor_step h
    operand_step h
    close_record h fresh
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨⟨_, _, _⟩, _, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨_, push, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    cases Result.ok_injective h
    exact Or.inr (.inr ⟨⟨_, _, _, _, num, fresh, push⟩, rfl, rfl⟩)
  cursor_step h
  option_step h
  literal_step h
  cursor_step h
  close_record h fresh
  replace h := bind_eq_ok h; rcases h with ⟨seen, view, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨⟨_, _, _⟩, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨_, push, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  cases Result.ok_injective h
  obtain ⟨ns, lv, ex⟩ := read_part view
  rw [ns] at push
  exact Or.inr (.inr ⟨⟨_, _, _, _, num, fresh, push⟩, lv, ex⟩)

private theorem levels (tag : bytes.val[2]? = some 105#u8) (kind : bytes.val[3]? = some 108#u8)
    (h : s.fast_line_other bytes hints buf = .ok (o, t, buf')) :
    OtherPost s buf o t buf' := by
  rw [parse.Input.fast_line_other] at h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨start, hs, h⟩
  have two : start = some 105#u8 := (Result.ok_injective hs).symm.trans tag
  subst start
  replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
  have three : x = some 108#u8 := (Result.ok_injective hx).symm.trans kind
  subst x
  replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
  have test : b = false := (Result.ok_injective hb).symm
  subst b
  replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
  have three : x = some 108#u8 := (Result.ok_injective hx).symm.trans kind
  subst x
  replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
  have test : b = true := (Result.ok_injective hb).symm
  subst b
  literal_step h
  replace h := bind_eq_ok h; rcases h with ⟨⟨id, _⟩, num, h⟩
  rcases id with _ | key
  · other_miss h
  replace h := bind_eq_ok h; rcases h with ⟨opt, _, h⟩
  rcases opt with _ | letter
  · other_miss h
  dsimp only at h
  split at h
  case h_5 => other_miss h
  -- max and imax each consume two operands, succ and param one.
  case' h_3 => operand_step h
  case' h_4 => operand_step h
  all_goals
    operand_step h
    close_record h fresh
    replace h := bind_eq_ok h; rcases h with ⟨⟨_, _⟩, _, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨_, push, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    cases Result.ok_injective h
    exact Or.inr (.inl ⟨⟨_, _, _, _, num, fresh, push⟩, rfl, rfl⟩)

private theorem expressions (tag : bytes.val[2]? = some 105#u8) (kind : bytes.val[3]? = some 101#u8)
    (h : s.fast_line_other bytes hints buf = .ok (o, t, buf')) :
    OtherPost s buf o t buf' := by
  rw [parse.Input.fast_line_other] at h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨start, hs, h⟩
  have two : start = some 105#u8 := (Result.ok_injective hs).symm.trans tag
  subst start
  replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
  have three : x = some 101#u8 := (Result.ok_injective hx).symm.trans kind
  subst x
  replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
  have test : b = true := (Result.ok_injective hb).symm
  subst b
  literal_step h
  replace h := bind_eq_ok h; rcases h with ⟨⟨id, _⟩, num, h⟩
  rcases id with _ | key
  · other_miss h
  replace h := bind_eq_ok h; rcases h with ⟨opt, _, h⟩
  rcases opt with _ | letter
  · other_miss h
  dsimp only at h
  split at h
  -- letE accepts either nondep literal and rejoins before type and value.
  · operand_step h
    operand_step h
    literal_step h
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨⟨nondep, _⟩, _, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨r, hr, h⟩
    rcases r with _ | early
    case inr =>
      rcases nondep with _ | ⟨⟩
      case some => cases Result.ok_injective hr
      replace hr := bind_eq_ok hr; rcases hr with ⟨_, _, hr⟩
      replace hr := bind_eq_ok hr; rcases hr with ⟨⟨flag, _⟩, _, hr⟩
      cases flag <;> cases Result.ok_injective hr
      other_miss h
    operand_step h
    operand_step h
    close_record h fresh
    replace h := bind_eq_ok h; rcases h with ⟨⟨_, _⟩, _, h⟩
    cases rec : s.recording_deps
    · rw [rec] at h
      expr_push h num fresh
    rw [rec] at h
    replace h := bind_eq_ok h; rcases h with ⟨flag, _, h⟩
    cases flag
    · expr_push h num fresh
    replace h := bind_eq_ok h; rcases h with ⟨flag, _, h⟩
    cases flag
    · expr_push h num fresh
    replace h := bind_eq_ok h; rcases h with ⟨flag, _, h⟩
    cases flag
    · expr_push h num fresh
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    expr_push h num fresh
  -- proj converts its field index before looking up the structure and name.
  · literal_step h
    cursor_step h
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    option_step h
    operand_step h
    operand_step h
    close_record h fresh
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨⟨_, _⟩, _, h⟩
    cases rec : s.recording_deps
    · rw [rec] at h
      expr_push h num fresh
    rw [rec] at h
    replace h := bind_eq_ok h; rcases h with ⟨flag, _, h⟩
    cases flag
    · expr_push h num fresh
    replace h := bind_eq_ok h; rcases h with ⟨flag, _, h⟩
    cases flag
    · expr_push h num fresh
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    expr_push h num fresh
  -- sort checks one more key byte before the level operand.
  · replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨flag, _, h⟩
    cases flag
    · other_miss h
    operand_step h
    close_record h fresh
    replace h := bind_eq_ok h; rcases h with ⟨⟨_, _⟩, _, h⟩
    cases rec : s.recording_deps
    · rw [rec] at h
      expr_push h num fresh
    rw [rec] at h
    replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
    expr_push h num fresh
  · other_miss h

private theorem selector {x : Option Std.U8} {b : Std.U8}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) x (some b) = .ok true) :
    x = some b := by
  cases x with
  | none => cases Result.ok_injective h
  | some a =>
    have eq : decide (a = b) = true := Result.ok_injective h
    exact congrArg some (of_decide_eq_true eq)

/-- Each successful noncompound arm has a decimal identifier checked against
the original map. A miss returns the original input and name buffer. -/
theorem other :
  ∀ (s : parse.Input) bytes hints buf o t buf',
    s.fast_line_other bytes hints buf = .ok (o, t, buf') →
      match o with
      | none => t = s ∧ buf' = buf
      | some _ => One ViaFresh s t := by
  intro s bytes hints buf o t buf' run
  have h := run
  rw [parse.Input.fast_line_other] at h
  replace h := bind_eq_ok h; rcases h with ⟨_, _, h⟩
  replace h := bind_eq_ok h; rcases h with ⟨tag, hs, h⟩
  have two : bytes.val[2]? = tag := Result.ok_injective hs
  rcases tag with _ | i
  · other_miss h
  dsimp only at h
  split at h
  · have e : bytes.val[2]? = some 105#u8 := two
    replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
    cases b
    case true =>
      have three : bytes.val[3]? = x := Result.ok_injective hx
      exact expressions e (three.trans (selector hb)) run
    replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
    cases b
    case true =>
      have three : bytes.val[3]? = x := Result.ok_injective hx
      exact levels e (three.trans (selector hb)) run
    replace h := bind_eq_ok h; rcases h with ⟨x, hx, h⟩
    replace h := bind_eq_ok h; rcases h with ⟨b, hb, h⟩
    cases b
    case true =>
      have three : bytes.val[3]? = x := Result.ok_injective hx
      exact names e (three.trans (selector hb)) run
    other_miss h
  · exact bound two run
  · exact constant two run
  · other_miss h

end LeapRefinement.Reader.IndexBounds.Fast
