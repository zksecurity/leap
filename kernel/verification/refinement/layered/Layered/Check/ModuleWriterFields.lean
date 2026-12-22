import Layered.Check.ModuleReader

/-! # Independent readings of fields appended by the section writer -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev Writer := parse.artifact.wire.Writer

/-- An emitted suffix reads back as one field, preserving the bytes that follow it. -/
def FieldOutput {α : Type} (before after : Writer)
    (field : Leap.EndStatement.ModuleWire.Field α) (value : α) : Prop :=
  ∃ emitted : WireBytes, writerBytes after = writerBytes before ++ emitted ∧
    ∀ suffix, reads field (emitted ++ suffix) value suffix

theorem FieldOutput.bind {α β : Type} {before middle after : Writer}
    {field : Leap.EndStatement.ModuleWire.Field α} {more : α → Leap.EndStatement.ModuleWire.Field β}
    {a : α} {b : β}
    (first : FieldOutput before middle field a) (rest : FieldOutput middle after (more a) b) :
    FieldOutput before after (field >>= more) b := by
  obtain ⟨bytes, startBytes, parsed⟩ := first
  obtain ⟨tail, appended, readRest⟩ := rest
  refine ⟨bytes ++ tail, by rw [appended, startBytes, List.append_assoc], ?_⟩
  intro suffix
  have one := parsed (tail ++ suffix)
  have two := readRest suffix
  simp only [reads] at one two
  simp only [reads, List.append_assoc, Bind.bind, StateT.bind, one, Option.bind_some, two]

theorem FieldOutput.pure {α : Type} {writer : Writer} (value : α) :
    FieldOutput writer writer (pure value) value :=
  ⟨[], by simp, fun _ => rfl⟩

theorem byte_output {before after : Writer} {b : U8} (call : before.byte b = Result.ok after) :
    FieldOutput before after readByte (UInt8.ofNat b.val) :=
  ⟨[UInt8.ofNat b.val], by simp [writerBytes, write_byte_bytes call], fun _ => rfl⟩

theorem word_output {before after : Writer} {word : U32}
    (call : before.u32 word = Result.ok after) : FieldOutput before after readU32 word.val := by
  let bytes := (writerBytes after).drop (writerBytes before).length
  exact ⟨bytes, by simp only [bytes, writerBytes, write_u32_bytes call, List.map_append, List.drop_left],
    writer_u32_fields call⟩

theorem count_output {before after : Writer} {count : Usize}
    (call : before.count count = Result.ok (.Ok (), after)) : FieldOutput before after readU32 count.val := by
  obtain ⟨word, narrowed, written⟩ := written_count_word call
  rw [← index32_value narrowed]
  exact word_output written

theorem row_output {before after : Writer} {row : parse.artifact.wire.Row}
    (call : before.row row = Result.ok after) : FieldOutput before after readRow (wireRow row) := by
  let bytes := (writerBytes after).drop (writerBytes before).length
  exact ⟨bytes, by simp only [bytes, writerBytes, write_row_bytes call, List.map_append, List.drop_left],
    fun suffix => readRow_of_raw (writer_row_fields call suffix)⟩

theorem raw_output {before after : Writer} {data : Slice U8}
    (call : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 before.bytes data = Result.ok after.bytes) :
    FieldOutput before after (takeBytes data.val.length) (data.val.map (fun b => UInt8.ofNat b.val)) := by
  let bytes := data.val.map (fun b => UInt8.ofNat b.val)
  refine ⟨bytes, by simp only [writerBytes, append_bytes call, List.map_append, bytes], ?_⟩
  intro suffix
  have width : bytes.length = data.val.length := by simp [bytes]
  rw [← width]
  simp [reads, takeBytes, List.length_append, bytes]

theorem counted_output {α : Type} {before middle after : Writer}
    {field : Nat → Leap.EndStatement.ModuleWire.Field α} {value : α} {minWidth : Nat}
    {count : Usize} {emitted : WireBytes} (positive : 0 < minWidth)
    (wroteCount : before.count count = Result.ok (.Ok (), middle))
    (enough : count.val * minWidth ≤ emitted.length)
    (appended : writerBytes after = writerBytes middle ++ emitted)
    (parsed : ∀ suffix, reads (field count.val) (emitted ++ suffix) value suffix) :
    FieldOutput before after (readCount minWidth >>= field) value := by
  obtain ⟨first, firstAt, firstRead⟩ := count_output wroteCount
  refine ⟨first ++ emitted, by rw [appended, firstAt, List.append_assoc], ?_⟩
  intro suffix
  have countAt := firstRead (emitted ++ suffix)
  have tailAt := parsed suffix
  have room : count.val ≤ (emitted.length + suffix.length) / minWidth := by
    exact (Nat.le_div_iff_mul_le positive).mpr (enough.trans (Nat.le_add_right _ _))
  simp only [reads] at countAt tailAt
  simp [reads, Bind.bind, StateT.bind, readCount, List.append_assoc, countAt, guard, positive, room, tailAt]

theorem bytes_output {before after : Writer} {source : Slice U8}
    (call : before.blob source = Result.ok (.Ok (), after)) :
    FieldOutput before after readBytes (source.val.map fun b => UInt8.ofNat b.val) := by
  obtain ⟨counted, countAt, written⟩ := write_blob_fields call
  let bytes := source.val.map (fun b => UInt8.ofNat b.val)
  have appended : writerBytes after = writerBytes counted ++ bytes := by
    simp only [writerBytes, written, List.map_append, bytes]
  have width : (Slice.len source).val = bytes.length := by simp [bytes]
  refine counted_output (field := takeBytes) (minWidth := 1) (by decide)
    countAt (by simp [width]) appended ?_
  intro suffix
  simp [reads, width, takeBytes]
  rfl

theorem text_output {before after : Writer} {source : Str} {text : String}
    (call : before.blob source = Result.ok (.Ok (), after))
    (encoding : Leap.EndStatement.strToUTF8? source = some text) :
    FieldOutput before after readText text := by
  obtain ⟨counted, countAt, written⟩ := write_blob_fields call
  let bytes := source.val.map (fun b => UInt8.ofNat b.val)
  have appended : writerBytes after = writerBytes counted ++ bytes := by
    simp only [writerBytes, written, List.map_append, bytes]
  have width : (Slice.len source).val = bytes.length := by simp [bytes]
  have sameBytes : source.val.toArray.map (fun b => b.val.toUInt8) = bytes.toArray := by
    apply Array.ext'
    simp [bytes]
  have decoded : String.fromUTF8? ⟨bytes.toArray⟩ = some text := by
    simpa only [Leap.EndStatement.strToUTF8?, sameBytes] using encoding
  have parsed : ∀ suffix, reads (do
      let bs ← takeBytes (Slice.len source).val
      match String.fromUTF8? ⟨bs.toArray⟩ with
      | some value => pure value
      | none => failure) (bytes ++ suffix) text suffix := by
    intro suffix
    simp [reads, width, Bind.bind, StateT.bind, takeBytes, List.length_append, decoded,
      Pure.pure, StateT.pure]
  exact counted_output (field := fun n => do
    let bs ← takeBytes n
    match String.fromUTF8? ⟨bs.toArray⟩ with
    | some value => pure value
    | none => failure) (minWidth := 1) (by decide) countAt (by simp [width]) appended parsed

end Layered.Check.ModuleCodec
