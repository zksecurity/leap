import Layered.Check.ModuleNatural
import Layered.Check.ModuleTableRows

/-! # Independent decoding of the reader's structural table prefixes -/

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

/-- The selected structural-name operand and the corresponding interned
receiver key at the name record's own table prefix. -/
def NameRecordAt (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (input output : parse.Input) (id : U32) : NameRec → Prop
  | .root => id = 0#u32 ∧ output = input
  | .str parent text => ∃ ref key part environment,
      wireRow ref = parent ∧ parse.artifact.arena.resolve ref rows imported .Names = Result.ok (.Ok key) ∧
      Leap.EndStatement.strToUTF8? part = some text ∧ input.env.str_name key part = Result.ok (id, environment) ∧
      output = { input with env := environment }
  | .num parent words => ∃ ref key limbs part environment,
      wireRow ref = parent ∧ parse.artifact.arena.resolve ref rows imported .Names = Result.ok (.Ok key) ∧
      words = limbs.val.map UScalar.val ∧ num_bigint.biguint.BigUint.new limbs = Result.ok part ∧
      input.env.num_name key part = Result.ok (id, environment) ∧ output = { input with env := environment }

/-- The resolved operands of a universe record include the parameter bit
read together with each child. -/
def LevelRecordAt (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (flag : Bool) : LevelRec → level_ast.Univ → Prop
  | .zero, .Zero => flag = false
  | .param parent, .Param p => flag = true ∧ ∃ ref,
      wireRow ref = parent ∧ parse.artifact.arena.resolve ref rows imported .Names = Result.ok (.Ok p)
  | .succ child, .Succ u => ∃ ref, wireRow ref = child ∧ LevelRowAt rows imported ref u flag
  | .max left right, .Max u v | .imax left right, .IMax u v =>
    ∃ l r a b, wireRow l = left ∧ wireRow r = right ∧ flag = (a || b) ∧
      LevelRowAt rows imported l u a ∧ LevelRowAt rows imported r v b
  | _, _ => False

theorem ReadNameFields.decoded {rows imported input tag start appended id tail}
    {reader : parse.artifact.wire.Reader}
    (tagRead : reader.byte = Result.ok (.Ok tag, start))
    (fields : ReadNameFields rows imported input tag start appended id tail) :
    ∃ record, NameRecordAt rows imported input appended id record ∧
      reads readName (remainingBytes reader) record (remainingBytes tail) := by
  have tagBytes := reader_byte_fields tagRead
  simp only [reads] at tagBytes
  cases fields with
  | root =>
    exact ⟨.root, ⟨rfl, rfl⟩, by simp [reads, readName, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes]⟩
  | @str _ _ _ row _ _ _ _ read selected text interned =>
    obtain ⟨value, utf8, textBytes⟩ := reader_text_fields text
    simp only [reads] at textBytes
    exact ⟨.str (wireRow row) value, ⟨row, _, _, _, rfl, selected, utf8, interned, rfl⟩, by simp [reads, readName, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes,
        readRow_of_raw (reader_row_fields read), textBytes]⟩
  | @num _ _ _ row _ _ _ _ read selected number interned =>
    obtain ⟨words, numberBytes, value⟩ := reader_nat_fields number
    simp only [reads] at numberBytes
    exact ⟨.num (wireRow row) (words.val.map UScalar.val),
      ⟨row, _, words, _, _, rfl, selected, rfl, value, interned, rfl⟩, by simp [reads, readName, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes,
        readRow_of_raw (reader_row_fields read), numberBytes]⟩

theorem ReadLevelFields.decoded {rows imported tag start node flag tail}
    {reader : parse.artifact.wire.Reader}
    (tagRead : reader.byte = Result.ok (.Ok tag, start))
    (fields : ReadLevelFields rows imported tag start node flag tail) :
    ∃ record, LevelRecordAt rows imported flag record node ∧
      reads readLevel (remainingBytes reader) record (remainingBytes tail) := by
  have tagBytes := reader_byte_fields tagRead
  simp only [reads] at tagBytes
  cases fields with
  | zero =>
    exact ⟨.zero, rfl, by simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes]⟩
  | @param _ _ row _ read selected =>
    exact ⟨.param (wireRow row), ⟨rfl, row, rfl, selected⟩, by simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes,
        readRow_of_raw (reader_row_fields read)]⟩
  | succ read =>
    obtain ⟨ref, operand, selected⟩ := reader_level_fields read
    exact ⟨.succ (wireRow ref), ⟨ref, rfl, selected⟩, by simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes,
        readRow_of_raw operand]⟩
  | binary valid readLeft readRight =>
    obtain ⟨left, leftBytes, leftAt⟩ := reader_level_fields readLeft
    obtain ⟨right, rightBytes, rightAt⟩ := reader_level_fields readRight
    rcases valid with rfl | rfl
    · exact ⟨.max (wireRow left) (wireRow right),
        ⟨left, right, _, _, rfl, rfl, rfl, leftAt, rightAt⟩, by
        simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes, readRow_of_raw leftBytes,
          readRow_of_raw rightBytes]⟩
    · exact ⟨.imax (wireRow left) (wireRow right),
        ⟨left, right, _, _, rfl, rfl, rfl, leftAt, rightAt⟩, by
        simp [reads, readLevel, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagBytes, readRow_of_raw leftBytes,
          readRow_of_raw rightBytes]⟩

def NameOperandsAt (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (names : List U32) (records : List NameRec) : Prop :=
  ∀ i record, records[i]? = some record →
    ∃ (before after : parse.Input) (atRows : parse.artifact.arena.Rows) (key : U32),
      names[i]? = some key ∧ atRows = { rows with names := atRows.names } ∧
      atRows.names.val = rows.names.val ++ names.take i ∧
      NameRecordAt atRows imported before after key record

theorem NameRowReads.decoded {imported input reader rows names final tail result}
    (trace : NameRowReads imported input reader rows names final tail result) :
    ∃ records, reads (readMany names.length readName) (remainingBytes reader)
      records (remainingBytes tail) ∧ NameOperandsAt rows imported names records := by
  induction trace with
  | nil => exact ⟨[], rfl, fun _ _ impossible => by simp at impossible⟩
  | @cons input reader rows entries final tail result tag start appended id after nameRows
      tagAt fields pushed progress ih =>
    obtain ⟨record, here, wire⟩ := fields.decoded tagAt
    obtain ⟨records, rest, lookup⟩ := ih
    simp only [reads] at wire rest
    refine ⟨record :: records, ?_, ?_⟩
    · simp only [reads, List.length_cons, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, wire,
        rest, Option.bind_some]
    · intro i selected readAt
      cases i with
      | zero =>
        cases Option.some.inj readAt
        exact ⟨input, appended, rows, id, rfl, rfl, by simp, here⟩
      | succ i =>
        obtain ⟨before, output, atRows, key, keyAt, tables, namePrefix, nameAt⟩ := lookup i selected readAt
        refine ⟨before, output, atRows, key, keyAt, ?_, ?_, nameAt⟩
        · rw [tables]
        · simpa only [Leap.Refinement.Models.vec_push_val pushed, List.take_succ_cons, List.append_assoc,
            List.singleton_append] using namePrefix

def LevelOperandsAt (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (entries : List (U32 × Bool)) (records : List LevelRec) : Prop :=
  ∀ i record, records[i]? = some record →
    ∃ (before : parse.Input) (atRows : parse.artifact.arena.Rows) (key : U32)
        (node : level_ast.Univ) (param : Bool) (out : term.Universes),
      entries[i]? = some (key, param) ∧
      atRows = { rows with levels := atRows.levels, level_parameters := atRows.level_parameters } ∧
      atRows.levels.val = rows.levels.val ++ (entries.take i).map Prod.fst ∧
      atRows.level_parameters.val = rows.level_parameters.val ++ (entries.take i).map Prod.snd ∧
      LevelRecordAt atRows imported param record node ∧
      verified_level_store.intern before.t.u.levels before.t.u.map node = Result.ok (some key, out.levels, out.map)

theorem LevelRowReads.decoded {imported input reader rows entries final tail result}
    (trace : LevelRowReads imported input reader rows entries final tail result) :
    ∃ records, reads (readMany entries.length readLevel) (remainingBytes reader)
      records (remainingBytes tail) ∧ LevelOperandsAt rows imported entries records := by
  induction trace with
  | nil => exact ⟨[], rfl, fun _ _ impossible => by simp at impossible⟩
  | @cons input reader rows entries final tail result tag start node flag after level arena map levelRows flagRows
      tagAt fields interned levelPushed flagPushed progress ih =>
    obtain ⟨record, here, wire⟩ := fields.decoded tagAt
    obtain ⟨records, rest, lookup⟩ := ih
    simp only [reads] at wire rest
    refine ⟨record :: records, ?_, ?_⟩
    · simp only [reads, List.length_cons, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, wire,
        rest, Option.bind_some]
    · intro i selected readAt
      cases i with
      | zero =>
        cases Option.some.inj readAt
        exact ⟨input, rows, level, node, flag, ⟨arena, map⟩, rfl, rfl, by simp, by simp, here, interned⟩
      | succ i =>
        obtain ⟨before, atRows, key, node, param, built, keyAt, tables, levels, flags, levelAt, internAt⟩ :=
          lookup i selected readAt
        refine ⟨before, atRows, key, node, param, built, keyAt, ?_, ?_, ?_, levelAt, internAt⟩
        · rw [tables]
        · simpa only [Leap.Refinement.Models.vec_push_val levelPushed, List.take_succ_cons, List.map_cons,
            List.append_assoc, List.singleton_append] using levels
        · simpa only [Leap.Refinement.Models.vec_push_val flagPushed, List.take_succ_cons, List.map_cons,
            List.append_assoc, List.singleton_append] using flags

private theorem NameRowReads.table_frame {imported input reader rows names final tail result}
    (trace : NameRowReads imported input reader rows names final tail result) :
    result = { rows with names := result.names } := by
  induction trace with
  | nil => cases rows; rfl
  | cons _ _ _ _ ih => rw [ih]

private theorem LevelRowReads.name_frame {imported input reader rows entries final tail result}
    (trace : LevelRowReads imported input reader rows entries final tail result) :
    result.names = rows.names := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ih

/-- The two structural vectors at the reader's actual captures. Each
successful operand retains the prefix used before its interner call. -/
def StructuralReadsAt (rows result : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (names : List NameRec) (levels : List LevelRec) : Prop :=
  ∃ (nameKeys : List U32) (levelEntries : List (U32 × Bool)),
    result.names.val = rows.names.val ++ nameKeys ∧
    result.levels.val = rows.levels.val ++ levelEntries.map Prod.fst ∧
    result.level_parameters.val = rows.level_parameters.val ++ levelEntries.map Prod.snd ∧
    NameOperandsAt rows imported nameKeys names ∧
    LevelOperandsAt { rows with names := result.names } imported levelEntries levels

/-- The structural table pass consumes two counted prefixes of the independent
decoder, ending at the declaration directory. -/
theorem read_tables_decoded {input final : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {rows result : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows}
    (call : parse.artifact.arena.read_tables input reader imported rows =
      Result.ok (.Ok (), final, tail, result)) :
    ∃ names levels middle,
      reads (readVec 1 readName) (remainingBytes reader) names (remainingBytes middle) ∧
      reads (readVec 1 readLevel) (remainingBytes middle) levels (remainingBytes tail) ∧
      StructuralReadsAt rows result imported names levels := by
  obtain ⟨nameCount, nameStart, nameKeys, _, middle, named, levelCount, levelStart, levelEntries,
    countedNames, nameLength, nameRun, countedLevels, levelLength, levelRun⟩ := read_tables_rows call
  obtain ⟨names, readNames, nameFields⟩ := nameRun.decoded
  obtain ⟨levels, readLevels, levelFields⟩ := levelRun.decoded
  have namedAt : named = { rows with names := result.names } := by
    rw [levelRun.name_frame]
    exact nameRun.table_frame
  have keys : result.names.val = rows.names.val ++ nameKeys := by
    rw [levelRun.name_frame]
    exact nameRun.handles
  obtain ⟨levelsAt, flagsAt⟩ := levelRun.handles
  rw [namedAt] at levelsAt flagsAt levelFields
  have nameCountRead := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countedNames
  have levelCountRead := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countedLevels
  change readCount 1 (remainingBytes reader) = some (nameCount.val, remainingBytes nameStart) at nameCountRead
  change readCount 1 (remainingBytes middle) = some (levelCount.val, remainingBytes levelStart) at levelCountRead
  simp only [reads, nameLength] at readNames
  simp only [reads, levelLength] at readLevels
  exact ⟨names, levels, middle, by
    simp only [reads, readVec, Bind.bind, StateT.bind, nameCountRead, Option.bind_some, readNames], by
    simp only [reads, readVec, Bind.bind, StateT.bind, levelCountRead, Option.bind_some, readLevels],
    nameKeys, levelEntries, keys, levelsAt, flagsAt, nameFields, levelFields⟩

end Layered.Check.ModuleCodec
