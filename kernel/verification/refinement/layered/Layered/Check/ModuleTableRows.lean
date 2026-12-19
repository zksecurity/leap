import Layered.Check.ModuleReader
import Layered.Terms.Poly
import LeapRefinement.Levels.Store
import Layered.Check.Instantiate
import Layered.Check.Unwind

/-! # Name and universe table reads in section order -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val slice_get_usize_spec)
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check.ModuleCodec

/-- The type and field order of a decoded universe row. -/
inductive ReadLevelFields (rows : parse.artifact.arena.Rows)
    (imported : Slice parse.artifact.InstalledRows) :
    U8 → parse.artifact.wire.Reader → level_ast.Univ → Bool →
    parse.artifact.wire.Reader → Prop
  | zero {reader} : ReadLevelFields rows imported 0#u8 reader .Zero false reader
  | param {reader tail row parameter}
      (read : reader.row = Result.ok (.Ok row, tail))
      (resolved : parse.artifact.arena.resolve row rows imported .Names = Result.ok (.Ok parameter)) :
      ReadLevelFields rows imported 1#u8 reader (.Param parameter) true tail
  | succ {reader tail child flag}
      (read : parse.artifact.arena.read_level reader rows imported = Result.ok (.Ok (child, flag), tail)) :
      ReadLevelFields rows imported 2#u8 reader (.Succ child) flag tail
  | binary {tag reader middle tail left right flagL flagR}
      (tagValid : tag = 3#u8 ∨ tag = 4#u8)
      (readLeft : parse.artifact.arena.read_level reader rows imported =
        Result.ok (.Ok (left, flagL), middle))
      (readRight : parse.artifact.arena.read_level middle rows imported =
        Result.ok (.Ok (right, flagR), tail)) :
      ReadLevelFields rows imported tag reader
        (if tag = 3#u8 then .Max left right else .IMax left right) (flagL || flagR) tail

/-- Ordered universe rows and their actual interner calls. -/
inductive LevelRowReads (imported : Slice parse.artifact.InstalledRows) :
    parse.Input → parse.artifact.wire.Reader → parse.artifact.arena.Rows →
    List (U32 × Bool) → parse.Input → parse.artifact.wire.Reader →
    parse.artifact.arena.Rows → Prop
  | nil {input reader rows} : LevelRowReads imported input reader rows ([] : List _) input reader rows
  | cons {input reader rows entries final tail result tag start node flag after level arena map
      levelRows flagRows}
      (readTag : reader.byte = Result.ok (.Ok tag, start))
      (fields : ReadLevelFields rows imported tag start node flag after)
      (intern : verified_level_store.intern input.t.u.levels input.t.u.map node =
        Result.ok (some level, arena, map))
      (levelPushed : rows.levels.push level = Result.ok levelRows)
      (flagPushed : rows.level_parameters.push flag = Result.ok flagRows)
      (following : LevelRowReads imported
        { input with t := { input.t with u := ⟨arena, map⟩ } } after
        { rows with levels := levelRows, level_parameters := flagRows } entries final tail result) :
      LevelRowReads imported input reader rows ((level, flag) :: entries) final tail result

/-- Each universe table row preserves any store invariant closed under interning. -/
theorem LevelRowReads.level_invariant {imported input reader rows entries output tail result}
    {P : term.Universes → Prop}
    (read : LevelRowReads imported input reader rows entries output tail result)
    (intern : ∀ {u node level arena map}, P u →
      verified_level_store.intern u.levels u.map node = Result.ok (some level, arena, map) →
        P { levels := arena, map })
    (valid : P input.t.u) : P output.t.u := by
  induction read with
  | nil => exact valid
  | cons _ _ called _ _ _ ih =>
    exact ih (intern (u := _) valid called)

abbrev TableResult :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input ×
    parse.artifact.wire.Reader × parse.artifact.arena.Rows

abbrev Tables :=
  parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows

def tableCompletion : TableResult ⊕ Tables → TableResult
  | .inl rejected => rejected
  | .inr (input, tail, rows) => (.Ok (), input, tail, rows)

private def LevelFieldResult (rows : parse.artifact.arena.Rows)
    (imported : Slice parse.artifact.InstalledRows) (tag : U8) (reader : parse.artifact.wire.Reader) :
    (parse.artifact.wire.Reader × level_ast.Univ × Bool) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader) → Prop
  | .inl (after, node, flag) => ReadLevelFields rows imported tag reader node flag after
  | .inr (.Ok (), _) => False
  | .inr (.Err _, _) => True

private theorem intern_refused {a a' : verified_arena.Arena level_ast.Univ}
    {map map' : verified_interner.Interner level_ast.Univ U32} {node : level_ast.Univ}
    (call : verified_level_store.intern a map node = Result.ok (none, a', map')) :
    a' = a ∧ map' = map := by
  unfold verified_level_store.intern at call
  unwind call
  all_goals cases Result.ok_injective call
  all_goals exact ⟨rfl, rfl⟩

private theorem read_level_prefix (imported : Slice parse.artifact.InstalledRows)
    (namesCount levelsCount : Usize) (nameSuffix : Slice U8) :
    ∀ input reader rows index returned status final tail result,
      parse.artifact.arena.read_tables_loop0_loop0 imported input reader rows namesCount
        index levelsCount nameSuffix = Result.ok returned →
      tableCompletion returned = (status, final, tail, result) →
      ∃ entries cursor, LevelRowReads imported input reader rows entries final cursor result ∧
        (status = .Ok () → cursor = tail ∧ entries.length = levelsCount.val - index.val) := by
  intro input reader rows index returned verdict final tail result
  generalize measured : levelsCount.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input reader rows index
      returned verdict final tail result with
  | ind remaining ih =>
    intro call completed
    rw [parse.artifact.arena.read_tables_loop0_loop0] at call
    split at call
    · rename_i more
      obtain ⟨⟨status, afterTag⟩, readTag, call⟩ := bind_eq_ok call
      cases status with
      | Err error =>
        dsimp! only at call
        simp only [bind_ok] at call
        rw [← Result.ok_injective call] at completed
        cases completed
        exact ⟨[], reader, .nil, by intro impossible; cases impossible⟩
      | Ok tag =>
        dsimp! only at call
        simp only [Aeneas.Std.bind_assoc] at call
        obtain ⟨candidate, decoded, call⟩ := bind_eq_ok call
        have fields : LevelFieldResult rows imported tag afterTag candidate := by
          split at decoded
          · cases Result.ok_injective decoded
            exact .zero
          · obtain ⟨⟨reference, next⟩, read, decoded⟩ := bind_eq_ok decoded
            cases reference with
            | Err error =>
              dsimp! only at decoded
              simp only [bind_ok] at decoded
              cases Result.ok_injective decoded
              trivial
            | Ok row =>
              dsimp! only at decoded
              simp only [Aeneas.Std.bind_assoc] at decoded
              obtain ⟨resolved, found, decoded⟩ := bind_eq_ok decoded
              cases resolved with
              | Err error =>
                dsimp! only at decoded
                simp only [bind_ok] at decoded
                cases Result.ok_injective decoded
                trivial
              | Ok nameId =>
                dsimp! only at decoded
                simp only [bind_ok] at decoded
                cases Result.ok_injective decoded
                exact .param read found
          · obtain ⟨⟨child, next⟩, read, decoded⟩ := bind_eq_ok decoded
            cases child with
            | Err error =>
              cases Result.ok_injective decoded
              trivial
            | Ok value =>
              cases value
              cases Result.ok_injective decoded
              exact .succ read
          · have tagValid : (3#u8 : U8) = 3#u8 ∨ (3#u8 : U8) = 4#u8 := Or.inl rfl
            obtain ⟨⟨left, middle⟩, readLeft, decoded⟩ := bind_eq_ok decoded
            cases left with
            | Err error =>
              cases Result.ok_injective decoded
              trivial
            | Ok left =>
              obtain ⟨left, flagL⟩ := left
              obtain ⟨⟨right, next⟩, readRight, decoded⟩ := bind_eq_ok decoded
              cases right with
              | Err error =>
                cases Result.ok_injective decoded
                trivial
              | Ok right =>
                obtain ⟨right, flagR⟩ := right
                have observed := ReadLevelFields.binary tagValid readLeft readRight
                have matchesTag : (3#8#uscalar : U8) = 3#u8 := by decide
                cases flagL <;>
                  dsimp! only at decoded <;>
                  rw [ite_eq_left matchesTag] at decoded <;>
                  simp only [ite_true, ite_false, bind_ok, Bool.false_eq_true] at decoded <;>
                  cases Result.ok_injective decoded <;> exact observed
          · have tagValid : (4#u8 : U8) = 3#u8 ∨ (4#u8 : U8) = 4#u8 := Or.inr rfl
            obtain ⟨⟨left, middle⟩, readLeft, decoded⟩ := bind_eq_ok decoded
            cases left with
            | Err error =>
              cases Result.ok_injective decoded
              trivial
            | Ok left =>
              obtain ⟨left, flagL⟩ := left
              obtain ⟨⟨right, next⟩, readRight, decoded⟩ := bind_eq_ok decoded
              cases right with
              | Err error =>
                cases Result.ok_injective decoded
                trivial
              | Ok right =>
                obtain ⟨right, flagR⟩ := right
                have observed := ReadLevelFields.binary tagValid readLeft readRight
                have different : (4#8#uscalar : U8) ≠ 3#u8 := by decide
                cases flagL <;>
                  dsimp! only at decoded <;>
                  rw [ite_eq_right different] at decoded <;>
                  simp only [ite_true, ite_false, bind_ok, Bool.false_eq_true] at decoded <;>
                  cases Result.ok_injective decoded <;> exact observed
          · obtain ⟨_, _, failure⟩ := bind_eq_ok decoded
            cases Result.ok_injective failure
            trivial
        rcases candidate with ⟨after, node, flag⟩ | ⟨failure, stop⟩
        · dsimp! only at call
          simp only [Aeneas.Std.bind_assoc] at call
          obtain ⟨⟨id, arena, map⟩, interned, call⟩ := bind_eq_ok call
          cases id with
          | none =>
            simp only [core.option.Option.ok_or] at call
            dsimp! only at call
            simp only [bind_ok, Aeneas.Std.bind_assoc] at call
            obtain ⟨_, _, failure⟩ := bind_eq_ok call
            rw [← Result.ok_injective failure] at completed
            obtain ⟨rfl, rfl⟩ := intern_refused interned
            cases completed
            exact ⟨[], reader, .nil, by intro impossible; cases impossible⟩
          | some level =>
            simp only [core.option.Option.ok_or] at call
            dsimp! only at call
            simp only [bind_ok, Aeneas.Std.bind_assoc] at call
            obtain ⟨levelRows, levelPushed, call⟩ := bind_eq_ok call
            obtain ⟨flagRows, flagPushed, call⟩ := bind_eq_ok call
            simp only [lift, bind_ok] at call
            let next := index.wrapping_add 1#usize
            change index.val < levelsCount.val at more
            have farther : next.val = index.val + 1 :=
              usize_wrapping_succ_val index more (by scalar_tac)
            have shorter : levelsCount.val - next.val < remaining := by omega
            obtain ⟨entries, cursor, readRest, accepted⟩ :=
              ih _ shorter _ _ _ next returned verdict final tail result rfl call completed
            refine ⟨(level, flag) :: entries, cursor,
              .cons readTag fields interned levelPushed flagPushed readRest, fun ok => ?_⟩
            obtain ⟨rfl, length⟩ := accepted ok
            refine ⟨rfl, ?_⟩
            simp only [List.length_cons, length, farther]
            omega
        · cases failure with
          | Ok accepted => cases accepted; exact False.elim fields
          | Err error =>
            simp only [bind_ok] at call
            rw [← Result.ok_injective call] at completed
            cases completed
            exact ⟨[], reader, .nil, by intro impossible; cases impossible⟩
    · rename_i done
      rw [← Result.ok_injective call] at completed
      cases completed
      change ¬index.val < levelsCount.val at done
      exact ⟨[], reader, .nil, fun _ => ⟨rfl, by simp only [List.length_nil]; omega⟩⟩



/-- A successful universe table read processes one typed row per count unit,
preserving their order and the interner's actual results. -/
theorem read_level_rows (imported : Slice parse.artifact.InstalledRows)
    (namesCount levelsCount : Usize) (nameSuffix : Slice U8) :
    ∀ input reader rows index returned final tail result,
      parse.artifact.arena.read_tables_loop0_loop0 imported input reader rows namesCount
        index levelsCount nameSuffix = Result.ok returned →
      tableCompletion returned = (.Ok (), final, tail, result) →
      ∃ entries, entries.length = levelsCount.val - index.val ∧
        LevelRowReads imported input reader rows entries final tail result := by
  intro input reader rows index returned final tail result call completed
  obtain ⟨entries, cursor, read, accepted⟩ :=
    read_level_prefix imported namesCount levelsCount nameSuffix
      input reader rows index returned (.Ok ()) final tail result call completed
  obtain ⟨rfl, count⟩ := accepted rfl
  exact ⟨entries, count, read⟩

/-- A decoded name is the root or an interned structural component. -/
inductive ReadNameFields (rows : parse.artifact.arena.Rows)
    (imported : Slice parse.artifact.InstalledRows) (input : parse.Input) :
    U8 → parse.artifact.wire.Reader → parse.Input → U32 →
    parse.artifact.wire.Reader → Prop
  | root {reader} : ReadNameFields rows imported input 0#u8 reader input 0#u32 reader
  | str {reader start tail row parent part id environment}
      (read : reader.row = Result.ok (.Ok row, start))
      (resolved : parse.artifact.arena.resolve row rows imported .Names = Result.ok (.Ok parent))
      (text : start.text = Result.ok (.Ok part, tail))
      (intern : input.env.str_name parent part = Result.ok (id, environment)) :
      ReadNameFields rows imported input 1#u8 reader { input with env := environment } id tail
  | num {reader start tail row parent part id environment}
      (read : reader.row = Result.ok (.Ok row, start))
      (resolved : parse.artifact.arena.resolve row rows imported .Names = Result.ok (.Ok parent))
      (number : parse.artifact.arena.read_nat start = Result.ok (.Ok part, tail))
      (intern : input.env.num_name parent part = Result.ok (id, environment)) :
      ReadNameFields rows imported input 2#u8 reader { input with env := environment } id tail

/-- Ordered structural name rows and their actual allocation calls. -/
inductive NameRowReads (imported : Slice parse.artifact.InstalledRows) :
    parse.Input → parse.artifact.wire.Reader → parse.artifact.arena.Rows →
    List U32 → parse.Input → parse.artifact.wire.Reader → parse.artifact.arena.Rows → Prop
  | nil {input reader rows} : NameRowReads imported input reader rows ([] : List _) input reader rows
  | cons {input reader rows entries final tail result tag start appended id after nameRows}
      (readTag : reader.byte = Result.ok (.Ok tag, start))
      (fields : ReadNameFields rows imported input tag start appended id after)
      (pushed : rows.names.push id = Result.ok nameRows)
      (following : NameRowReads imported appended after { rows with names := nameRows }
        entries final tail result) :
      NameRowReads imported input reader rows (id :: entries) final tail result

private def NameFieldResult (rows : parse.artifact.arena.Rows)
    (imported : Slice parse.artifact.InstalledRows) (input : parse.Input)
    (tag : U8) (reader : parse.artifact.wire.Reader) :
    (parse.Input × parse.artifact.wire.Reader × U32) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) ×
        parse.Input × parse.artifact.wire.Reader) → Prop
  | .inl (appended, after, id) => ReadNameFields rows imported input tag reader appended id after
  | .inr (.Ok (), _, _) => False
  | .inr (.Err _, output, _) => output = input

private theorem read_name_prefix (imported : Slice parse.artifact.InstalledRows) (namesCount : Usize) :
    ∀ input reader rows index returned status final tail result,
      parse.artifact.arena.read_tables_loop0 imported input reader rows namesCount index =
        Result.ok returned →
      tableCompletion returned = (status, final, tail, result) →
      ∃ names afterNames cursor named levelStart levels levelTail,
        NameRowReads imported input reader rows names afterNames cursor named ∧
        LevelRowReads imported afterNames levelStart named levels final levelTail result ∧
        (status = .Ok () → ∃ levelCount, names.length = namesCount.val - index.val ∧
          cursor.count 1#usize = Result.ok (.Ok levelCount, levelStart) ∧
          levelTail = tail ∧ levels.length = levelCount.val) := by
  intro input reader rows index returned verdict final tail result
  generalize measured : namesCount.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input reader rows index
      returned verdict final tail result with
  | ind remaining ih =>
    intro call completed
    rw [parse.artifact.arena.read_tables_loop0] at call
    split at call
    · rename_i more
      obtain ⟨⟨status, afterTag⟩, readTag, call⟩ := bind_eq_ok call
      cases status with
      | Err error =>
        dsimp! only at call
        simp only [bind_ok] at call
        rw [← Result.ok_injective call] at completed
        cases completed
        exact ⟨[], input, reader, rows, reader, [], reader, .nil, .nil, by intro impossible; cases impossible⟩
      | Ok tag =>
        dsimp! only at call
        simp only [Aeneas.Std.bind_assoc] at call
        obtain ⟨candidate, decoded, call⟩ := bind_eq_ok call
        have fields : NameFieldResult rows imported input tag afterTag candidate := by
          split at decoded
          · cases Result.ok_injective decoded
            exact .root
          · obtain ⟨⟨reference, next⟩, read, decoded⟩ := bind_eq_ok decoded
            cases reference with
            | Err error =>
              dsimp! only at decoded
              simp only [bind_ok] at decoded
              cases Result.ok_injective decoded
              rfl
            | Ok row =>
              dsimp! only at decoded
              simp only [Aeneas.Std.bind_assoc] at decoded
              obtain ⟨selected, found, decoded⟩ := bind_eq_ok decoded
              cases selected with
              | Err error =>
                dsimp! only at decoded
                simp only [bind_ok] at decoded
                cases Result.ok_injective decoded
                rfl
              | Ok parent =>
                dsimp! only at decoded
                simp only [Aeneas.Std.bind_assoc] at decoded
                obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
                obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
                obtain ⟨fits, _, decoded⟩ := bind_eq_ok decoded
                cases fits with
                | Err error =>
                  dsimp! only at decoded
                  simp only [bind_ok] at decoded
                  cases Result.ok_injective decoded
                  rfl
                | Ok accepted =>
                  dsimp! only at decoded
                  have matchesTag : (1#8#uscalar : U8) = 1#u8 := by decide
                  rw [ite_eq_left matchesTag] at decoded
                  simp only [Aeneas.Std.bind_assoc] at decoded
                  obtain ⟨⟨payload, endRow⟩, text, decoded⟩ := bind_eq_ok decoded
                  cases payload with
                  | Err error =>
                    dsimp! only at decoded
                    simp only [bind_ok] at decoded
                    cases Result.ok_injective decoded
                    rfl
                  | Ok part =>
                    dsimp! only at decoded
                    simp only [Aeneas.Std.bind_assoc] at decoded
                    obtain ⟨⟨id, environment⟩, intern, done⟩ := bind_eq_ok decoded
                    dsimp! only at done
                    simp only [bind_ok] at done
                    cases Result.ok_injective done
                    exact .str read found text intern
          · obtain ⟨⟨reference, next⟩, read, decoded⟩ := bind_eq_ok decoded
            cases reference with
            | Err error =>
              dsimp! only at decoded
              simp only [bind_ok] at decoded
              cases Result.ok_injective decoded
              rfl
            | Ok row =>
              dsimp! only at decoded
              simp only [Aeneas.Std.bind_assoc] at decoded
              obtain ⟨selected, found, decoded⟩ := bind_eq_ok decoded
              cases selected with
              | Err error =>
                dsimp! only at decoded
                simp only [bind_ok] at decoded
                cases Result.ok_injective decoded
                rfl
              | Ok parent =>
                dsimp! only at decoded
                simp only [Aeneas.Std.bind_assoc] at decoded
                obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
                obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
                obtain ⟨fits, _, decoded⟩ := bind_eq_ok decoded
                cases fits with
                | Err error =>
                  dsimp! only at decoded
                  simp only [bind_ok] at decoded
                  cases Result.ok_injective decoded
                  rfl
                | Ok accepted =>
                  have different : (2#8#uscalar : U8) ≠ 1#u8 := by decide
                  dsimp! only at decoded
                  rw [ite_eq_right different] at decoded
                  simp only [Aeneas.Std.bind_assoc] at decoded
                  obtain ⟨⟨payload, endRow⟩, number, decoded⟩ := bind_eq_ok decoded
                  cases payload with
                  | Err error =>
                    dsimp! only at decoded
                    simp only [bind_ok] at decoded
                    cases Result.ok_injective decoded
                    rfl
                  | Ok part =>
                    dsimp! only at decoded
                    simp only [Aeneas.Std.bind_assoc] at decoded
                    obtain ⟨⟨id, environment⟩, intern, done⟩ := bind_eq_ok decoded
                    dsimp! only at done
                    simp only [bind_ok] at done
                    cases Result.ok_injective done
                    exact .num read found number intern
          · obtain ⟨_, _, failure⟩ := bind_eq_ok decoded
            cases Result.ok_injective failure
            rfl
        rcases candidate with ⟨appended, after, id⟩ | ⟨failure, stoppedInput, stop⟩
        · dsimp! only at call
          simp only [Aeneas.Std.bind_assoc] at call
          obtain ⟨names, pushed, call⟩ := bind_eq_ok call
          simp only [lift, bind_ok] at call
          let next := index.wrapping_add 1#usize
          change index.val < namesCount.val at more
          have farther : next.val = index.val + 1 :=
            usize_wrapping_succ_val index more (by scalar_tac)
          have shorter : namesCount.val - next.val < remaining := by omega
          obtain ⟨names, afterNames, cursor, named, levelStart, levels, levelTail, readRest,
            levelReads, accepted⟩ :=
            ih _ shorter _ _ _ next returned verdict final tail result rfl call completed
          refine ⟨id :: names, afterNames, cursor, named, levelStart, levels, levelTail,
            .cons readTag fields pushed readRest, levelReads, fun ok => ?_⟩
          obtain ⟨count, length, counted, tailEq, levelsLen⟩ := accepted ok
          refine ⟨count, ?_, counted, tailEq, levelsLen⟩
          simp only [List.length_cons, length, farther]
          omega
        · cases failure with
          | Ok accepted => cases accepted; exact False.elim fields
          | Err error =>
            simp only [bind_ok] at call
            rw [← Result.ok_injective call] at completed
            subst stoppedInput
            cases completed
            exact ⟨[], input, reader, rows, reader, [], reader, .nil, .nil, by intro impossible; cases impossible⟩
    · rename_i done
      obtain ⟨⟨status, levelStart⟩, counted, call⟩ := bind_eq_ok call
      cases status with
      | Err error =>
        dsimp! only at call
        simp only [bind_ok] at call
        rw [← Result.ok_injective call] at completed
        cases completed
        exact ⟨[], input, reader, rows, reader, [], reader, .nil, .nil, by intro impossible; cases impossible⟩
      | Ok levelCount =>
        dsimp! only at call
        simp only [Aeneas.Std.bind_assoc] at call
        obtain ⟨levelResult, decodedLevels, call⟩ := bind_eq_ok call
        have same : levelResult = returned := by
          cases levelResult <;> simp only [bind_ok] at call <;> exact Result.ok_injective call
        subst returned
        obtain ⟨levels, levelTail, levelReads, accepted⟩ :=
          read_level_prefix imported namesCount levelCount reader.remaining input levelStart rows
            0#usize levelResult verdict final tail result decodedLevels completed
        refine ⟨[], input, reader, rows, levelStart, levels, levelTail, .nil, levelReads, fun ok => ?_⟩
        obtain ⟨tailEq, levelLength⟩ := accepted ok
        refine ⟨levelCount, ?_, counted, tailEq, by simpa using levelLength⟩
        change ¬index.val < namesCount.val at done
        simp only [List.length_nil]
        omega


/-- A successful name-table read retains the ordered name rows before the
counted sequence of universe rows. -/
theorem read_name_rows (imported : Slice parse.artifact.InstalledRows) (namesCount : Usize) :
    ∀ input reader rows index returned final tail result,
      parse.artifact.arena.read_tables_loop0 imported input reader rows namesCount index =
        Result.ok returned →
      tableCompletion returned = (.Ok (), final, tail, result) →
      ∃ names afterNames cursor named levelCount levelStart levels,
        names.length = namesCount.val - index.val ∧
        NameRowReads imported input reader rows names afterNames cursor named ∧
        cursor.count 1#usize = Result.ok (.Ok levelCount, levelStart) ∧
        levels.length = levelCount.val ∧
        LevelRowReads imported afterNames levelStart named levels final tail result := by
  intro input reader rows index returned final tail result call completed
  obtain ⟨names, afterNames, cursor, named, levelStart, levels, levelTail, namesRead, levelsRead,
    accepted⟩ := read_name_prefix imported namesCount input reader rows index returned (.Ok ())
      final tail result call completed
  obtain ⟨levelCount, count, counted, rfl, levelLength⟩ := accepted rfl
  exact ⟨names, afterNames, cursor, named, levelCount, levelStart, levels, count,
    namesRead, counted, levelLength, levelsRead⟩

/-- Table decoding retains every executed interning step up to a returned success or rejection. -/
theorem read_tables_prefix {input final : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {rows result : parse.artifact.arena.Rows} {imported : Slice parse.artifact.InstalledRows}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : parse.artifact.arena.read_tables input reader imported rows =
      Result.ok (status, final, tail, result)) :
    ∃ start names afterNames cursor named levelStart levels levelTail,
      NameRowReads imported input start rows names afterNames cursor named ∧
      LevelRowReads imported afterNames levelStart named levels final levelTail result := by
  unfold parse.artifact.arena.read_tables at call
  obtain ⟨⟨count, start⟩, _, call⟩ := bind_eq_ok call
  cases count with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨reader, [], input, reader, rows, reader, [], reader, .nil, .nil⟩
  | Ok count =>
    obtain ⟨returned, decoded, call⟩ := bind_eq_ok call
    have completed : tableCompletion returned = (status, final, tail, result) := by
      rcases returned with rejected | ⟨output, remaining, readRows⟩ <;>
        exact Result.ok_injective call
    obtain ⟨names, namedInput, cursor, named, levelStart, levels, levelTail, readNames, readLevels, _⟩ :=
      read_name_prefix imported count input start rows 0#usize returned status final tail result
        decoded completed
    exact ⟨start, names, namedInput, cursor, named, levelStart, levels, levelTail, readNames, readLevels⟩

/-- The two counted structural tables expose their executed rows at the
cursor where the following declaration directory starts. -/
theorem read_tables_rows {input final : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {rows result : parse.artifact.arena.Rows} {imported : Slice parse.artifact.InstalledRows}
    (call : parse.artifact.arena.read_tables input reader imported rows =
      Result.ok (.Ok (), final, tail, result)) :
    ∃ nameCount nameStart names afterNames cursor named levelCount levelStart levels,
      reader.count 1#usize = Result.ok (.Ok nameCount, nameStart) ∧
      names.length = nameCount.val ∧
      NameRowReads imported input nameStart rows names afterNames cursor named ∧
      cursor.count 1#usize = Result.ok (.Ok levelCount, levelStart) ∧
      levels.length = levelCount.val ∧
      LevelRowReads imported afterNames levelStart named levels final tail result := by
  unfold parse.artifact.arena.read_tables at call
  obtain ⟨⟨status, nameStart⟩, counted, call⟩ := bind_eq_ok call
  cases status with
  | Err error => cases congrArg Prod.fst (Result.ok_injective call)
  | Ok nameCount =>
    obtain ⟨returned, decoded, call⟩ := bind_eq_ok call
    have completed : tableCompletion returned = (.Ok (), final, tail, result) := by
      rcases returned with rejected | ⟨output, remaining, readRows⟩ <;>
        exact Result.ok_injective call
    obtain ⟨names, afterNames, cursor, named, levelCount, levelStart, levels, count, namesRead,
      levelCounted, levelLength, levelsRead⟩ :=
      read_name_rows imported nameCount input nameStart rows 0#usize returned final tail result
        decoded completed
    exact ⟨nameCount, nameStart, names, afterNames, cursor, named, levelCount, levelStart, levels,
      counted, by simpa using count, namesRead, levelCounted, levelLength, levelsRead⟩


/-- The name table appends the parsed handles to the earlier rows in wire order. -/
theorem NameRowReads.handles {imported input reader rows names final tail result}
    (read : NameRowReads imported input reader rows names final tail result) :
    result.names.val = rows.names.val ++ names := by
  induction read with
  | nil => simp only [List.append_nil]
  | cons _ _ pushed _ ih =>
    simp only [ih, vec_push_val pushed, List.append_assoc, List.singleton_append]

/-- Name decoding leaves the term store and both level columns intact. -/
theorem NameRowReads.level_frame {imported input reader rows names final tail result}
    (read : NameRowReads imported input reader rows names final tail result) :
    final.t = input.t ∧ result.levels = rows.levels ∧ result.level_parameters = rows.level_parameters := by
  induction read with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ fields _ _ ih => cases fields <;> exact ih

/-- Universe IDs and parameter flags are parallel projections of the decoded rows. -/
theorem LevelRowReads.handles {imported input reader rows entries final tail result}
    (read : LevelRowReads imported input reader rows entries final tail result) :
    result.levels.val = rows.levels.val ++ entries.map Prod.fst ∧
      result.level_parameters.val = rows.level_parameters.val ++ entries.map Prod.snd := by
  induction read with
  | nil => simp only [List.map_nil, List.append_nil, and_self]
  | cons _ _ _ levelPushed flagPushed _ ih =>
    obtain ⟨levels, flags⟩ := ih
    simp only [levels, flags, vec_push_val levelPushed, vec_push_val flagPushed, List.map_cons,
      List.append_assoc, List.singleton_append, and_self]

/-- The parameter flag on a universe row certifies closedness when it is false. -/
def UniverseRowOK (arena : verified_arena.Arena level_ast.Univ) (key : U32) (parameters : Bool) : Prop :=
  key.val < arenaLen arena ∧ (parameters = false → LevelClosedA (arenaCell arena) key)

theorem UniverseRowOK.mono {before after : verified_arena.Arena level_ast.Univ} {key : U32} {flag : Bool}
    (row : UniverseRowOK before key flag) (grows : ArenaExtends before after)
    (beforeWF : LevelArenaWF before) (afterWF : LevelArenaWF after) : UniverseRowOK after key flag :=
  ⟨row.1.trans_le (arenaLen_le_of_extends beforeWF.mem afterWF.mem grows), fun closed => (row.2 closed).mono grows⟩

/-- Universe operands carry the live level and the parameter flag of their exact column. -/
def UniverseOperandsOK (arena : verified_arena.Arena level_ast.Univ) (rows : parse.artifact.arena.Rows)
    (imports : Slice parse.artifact.InstalledRows) : Prop :=
  ∀ reference key params, LevelRowAt rows imports reference key params → UniverseRowOK arena key params

def LocalUniversesOK (arena : verified_arena.Arena level_ast.Univ) (rows : parse.artifact.arena.Rows) : Prop :=
  rows.levels.val.length = rows.level_parameters.val.length ∧
  ∀ (i : Nat) key flag, rows.levels.val[i]? = some key → rows.level_parameters.val[i]? = some flag → UniverseRowOK arena key flag

theorem LocalUniversesOK.append {arena : verified_arena.Arena level_ast.Univ} {rows : parse.artifact.arena.Rows}
    {levelRows : alloc.vec.Vec U32} {flagRows : alloc.vec.Vec Bool} {level : U32} {flag : Bool}
    (localOK : LocalUniversesOK arena rows) (levelOrder : levelRows.val = rows.levels.val ++ [level])
    (flagOrder : flagRows.val = rows.level_parameters.val ++ [flag]) (new : UniverseRowOK arena level flag) :
    LocalUniversesOK arena { rows with levels := levelRows, level_parameters := flagRows } := by
  refine ⟨by simp [levelOrder, flagOrder, localOK.1], ?_⟩
  intro i key param atKey atFlag
  simp only [levelOrder, flagOrder] at atKey atFlag
  by_cases earlier : i < rows.levels.val.length
  · rw [List.getElem?_append_left earlier] at atKey
    rw [List.getElem?_append_left (by rwa [← localOK.1])] at atFlag
    exact localOK.2 _ _ _ atKey atFlag
  · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at atKey
    rw [List.getElem?_append_right (by rw [← localOK.1]; exact Nat.le_of_not_gt earlier)] at atFlag
    rw [← localOK.1] at atFlag
    generalize i - rows.levels.val.length = offset at atKey atFlag
    cases offset with
    | zero =>
      cases Option.some.inj atKey
      cases Option.some.inj atFlag
      exact new
    | succ _ => simp at atKey

def ImportedUniversesOK (arena : verified_arena.Arena level_ast.Univ) (imports : Slice parse.artifact.InstalledRows) : Prop :=
  ∀ (slot : Nat) (entry : parse.artifact.InstalledRows) (index : Usize) key flag, imports.val[slot]? = some entry →
    entry.level index = Result.ok (some (key, flag)) → UniverseRowOK arena key flag

theorem UniverseOperandsOK.of_columns {arena : verified_arena.Arena level_ast.Univ}
    {rows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    (localOK : LocalUniversesOK arena rows) (imported : ImportedUniversesOK arena imports) :
    UniverseOperandsOK arena rows imports := by
  intro reference key flag found
  unfold LevelRowAt at found
  split at found
  · unfold parse.artifact.arena.Rows.level at found
    simp only [slice_get_usize_spec, bind_ok, alloc.vec.Vec.deref, Slice.from_val] at found
    split at found
    · rename_i selected keyAt
      split at found
      · rename_i isFlag flagAt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective found))
        exact localOK.2 _ _ _ keyAt flagAt
      · cases Result.ok_injective found
    · cases Result.ok_injective found
  · obtain ⟨entry, present, picked⟩ := found
    exact imported reference.slot.val entry _ key flag present picked

private theorem ReadLevelFields.closed {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {tag : U8} {start tail : parse.artifact.wire.Reader}
    {node : level_ast.Univ} {flag : Bool} (read : ReadLevelFields rows imports tag start node flag tail)
    {arena arena' : verified_arena.Arena level_ast.Univ} (operands : UniverseOperandsOK arena rows imports)
    (grows : ArenaExtends arena arena') {key : U32} (cell : arenaCell arena' key.val = some node)
    (closed : flag = false) : LevelClosedA (arenaCell arena') key := by
  cases read with
  | zero => exact .zero cell
  | param _ _ => cases closed
  | succ read =>
    obtain ⟨reference, _, found⟩ := reader_level_fields read
    exact .succ cell ((operands _ _ _ found).2 closed |>.mono grows)
  | binary tagValid left right =>
    obtain ⟨leftRef, _, leftAt⟩ := reader_level_fields left
    obtain ⟨rightRef, _, rightAt⟩ := reader_level_fields right
    obtain ⟨leftFlag, rightFlag⟩ := Bool.or_eq_false_iff.mp closed
    have lhs := ((operands leftRef _ _ leftAt).2 leftFlag).mono grows
    have rhs := ((operands rightRef _ _ rightAt).2 rightFlag).mono grows
    split at cell
    · exact .max cell lhs rhs
    · exact .imax cell lhs rhs

/-- Reading universes preserves the arena and establishes both physical columns
needed by the subsequent term reader. -/
theorem LevelRowReads.universe_store {imports input reader rows entries output tail result}
    (read : LevelRowReads imports input reader rows entries output tail result)
    (wellFormed : LevelArenaWF input.t.u.levels) (localOK : LocalUniversesOK input.t.u.levels rows)
    (imported : ImportedUniversesOK input.t.u.levels imports) :
    LevelArenaWF output.t.u.levels ∧ ArenaExtends input.t.u.levels output.t.u.levels ∧
      LocalUniversesOK output.t.u.levels result ∧ ImportedUniversesOK output.t.u.levels imports ∧
      output.t = { input.t with u := output.t.u } := by
  induction read with
  | nil => exact ⟨wellFormed, ArenaExtends.refl _, localOK, imported, rfl⟩
  | @cons input reader rows entries final tail result tag start node flag after level arena map
      levelRows flagRows _ fields intern levelPushed flagPushed _ ih =>
    obtain ⟨arenaWF, grows, cell⟩ := intern_spec wellFormed intern
    have transport {key flag} (entry : UniverseRowOK input.t.u.levels key flag) : UniverseRowOK arena key flag :=
      entry.mono grows wellFormed arenaWF
    have new : UniverseRowOK arena level flag :=
      ⟨arenaWF.mem.some_lt cell, fields.closed (.of_columns localOK imported) grows cell⟩
    have prior : LocalUniversesOK arena rows :=
      ⟨localOK.1, fun i key flag found parameter => transport (localOK.2 i key flag found parameter)⟩
    have localNext := prior.append (vec_push_val levelPushed) (vec_push_val flagPushed) new
    obtain ⟨final, growth, localFinal, importsFinal, terms⟩ :=
      ih arenaWF localNext (fun slot entry index key flag found selected => transport (imported slot entry index key flag found selected))
    exact ⟨final, grows.trans growth, localFinal, importsFinal, terms⟩

end Layered.Check.ModuleCodec
