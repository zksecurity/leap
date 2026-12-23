import Layered.Check.ModuleDeclarationReads
import Layered.Check.ModuleDirectoryWrites
import Layered.Check.ModuleWriterFields
import Layered.Check.ModuleTableWrites

/-! # Payload names and declaration headers emitted by the artifact writer -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev WireOperand := parse.artifact.wire.Row

/-- Each vector entry records its selected name or declaration and the actual
encoder used to write its reference. -/
inductive PayloadNameWrites (declarations : Bool) :
    Writer → Encoder → List U32 → List WireOperand → Writer → Encoder → Prop
  | nil {writer encoder} : PayloadNameWrites declarations writer encoder ([] : List _) ([] : List _) writer encoder
  | cons {writer encoder key keys row records middle next final output}
      (selected : (if declarations then encoder.declaration key else encoder.name key) =
        Result.ok (.Ok row, next))
      (written : writer.row row = Result.ok middle)
      (rest : PayloadNameWrites declarations middle next keys records final output) :
    PayloadNameWrites declarations writer encoder (key :: keys) (row :: records) final output

private abbrev NameWriteReturn :=
  (core.result.Result Unit (error_ast.Error error.Diagnostic) × Writer × Encoder) ⊕ (Writer × Encoder)

private def nameWriteResult (declarations : Bool) (writer : Writer)
    (encoder : Encoder) (keys : List U32) : NameWriteReturn → Prop
  | .inl (.Err _, _, _) => True
  | .inl (.Ok _, _, _) => False
  | .inr (final, output) => ∃ records, PayloadNameWrites declarations writer encoder keys records final output

local macro "open_name_write " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

private theorem write_names_loop_fields (keys : Slice U32) :
    ∀ writer encoder declarations i saved returned,
      parse.artifact.decls.write_names_loop keys writer encoder declarations i saved = Result.ok returned →
      nameWriteResult declarations writer encoder (keys.val.drop i.val) returned := by
  partial_induct parse.artifact.decls.write_names_loop
  intro loop ih writer encoder declarations i saved returned call
  dsimp only at call
  split at call
  · rename_i more
    obtain ⟨key, indexed, call⟩ := bind_eq_ok call
    have indexed := slice_index_val indexed
    obtain ⟨selection, selected, call⟩ := bind_eq_ok call
    have selectedFields : ∀ after row, selection = .inl (after, row) →
        (if declarations then encoder.declaration key else encoder.name key) = Result.ok (.Ok row, after) := by
      intro after row same
      rw [same] at selected
      split at selected <;> rename_i mode
      all_goals
        obtain ⟨⟨status, next⟩, lookup, selected⟩ := bind_eq_ok selected
        cases status with
        | Err _ => cases Result.ok_injective selected
        | Ok actual =>
          have equal := Sum.inl.inj (Result.ok_injective selected)
          cases equal
          simpa [mode] using lookup
    cases selection with
    | inr stopped =>
      rcases stopped with ⟨status, _⟩
      cases status with
      | Err _ =>
        open_name_write call
        cases Result.ok_injective call
        trivial
      | Ok _ =>
        exfalso
        split at selected
        all_goals
          obtain ⟨⟨status, after⟩, _, selected⟩ := bind_eq_ok selected
          cases status <;> cases Result.ok_injective selected
    | inl pair =>
      rcases pair with ⟨next, row⟩
      open_name_write call
      obtain ⟨middle, written, call⟩ := bind_eq_ok call
      have following := ih middle next declarations (i.wrapping_add 1#usize) saved returned call
      cases returned with
      | inl stopped =>
        rcases stopped with ⟨status, _, _⟩
        cases status <;> exact following
      | inr accepted =>
        rcases accepted with ⟨final, output⟩
        obtain ⟨within, picked⟩ := indexed
        have step := usize_wrapping_succ_val i within keys.property
        obtain ⟨records, rest⟩ := following
        rw [step] at rest
        unfold nameWriteResult
        rw [List.drop_eq_getElem_cons within, ← picked]
        exact ⟨row :: records, .cons (selectedFields next row rfl) written rest⟩
  · rename_i done
    cases Result.ok_injective call
    have past : keys.val.length ≤ i.val := by simpa only [Slice.len_val] using Nat.le_of_not_gt done
    unfold nameWriteResult
    rw [List.drop_eq_nil_of_le past]
    exact ⟨[], .nil⟩

private theorem PayloadNameWrites.decoded {declarations writer encoder keys records final output}
    (trace : PayloadNameWrites declarations writer encoder keys records final output) :
    ∃ emitted : WireBytes,
      writerBytes final = writerBytes writer ++ emitted ∧
      emitted.length = 8 * keys.length ∧
      ∀ suffix, reads (readMany keys.length readRow) (emitted ++ suffix) (records.map wireRow) suffix := by
  induction trace with
  | nil => exact ⟨[], by simp, rfl, fun _ => rfl⟩
  | @cons writer encoder key keys row records middle next final output _ written _ ih =>
    obtain ⟨rest, restEq, restLen, decodeRest⟩ := ih
    let rowBytes := (writerBytes middle).drop (writerBytes writer).length
    have rowEq : writerBytes middle = writerBytes writer ++ rowBytes := by
      simp only [rowBytes, writerBytes, write_row_bytes written, List.map_append, List.drop_left]
    refine ⟨rowBytes ++ rest, ?_, ?_, ?_⟩
    · simp only [restEq, rowEq, List.append_assoc]
    · have rowLen : rowBytes.length = 8 := by simp [rowBytes, writerBytes, write_row_bytes written]
      simp only [List.length_append, List.length_cons, rowLen, restLen]
      omega
    · intro suffix
      have rowRead := readRow_of_raw (writer_row_fields written (rest ++ suffix))
      have tailRead := decodeRest suffix
      simp only [reads] at rowRead tailRead
      simp [reads, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, List.append_assoc,
        rowBytes, rowRead, tailRead]

/-- The counted name vector uses the exact input list and the qualifying mode
selected by the writer. -/
theorem write_payload_names {writer final : Writer} {encoder output : Encoder}
    {keys : Slice U32} {declarations : Bool}
    (call : parse.artifact.decls.write_names writer keys encoder declarations = Result.ok (.Ok (), final, output)) :
    ∃ (counted : Writer) (records : List WireOperand) (emitted : WireBytes),
      writer.count (Slice.len keys) = Result.ok (.Ok (), counted) ∧
      PayloadNameWrites declarations counted encoder keys.val records final output ∧
      writerBytes final = writerBytes writer ++ emitted ∧
      ∀ suffix, reads (readVec 8 readRow) (emitted ++ suffix) (records.map wireRow) suffix := by
  unfold parse.artifact.decls.write_names at call
  obtain ⟨⟨status, counted⟩, countAt, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok _ =>
    obtain ⟨returned, loop, call⟩ := bind_eq_ok call
    have observed := write_names_loop_fields keys counted encoder declarations 0#usize encoder.input returned loop
    cases returned with
    | inl stopped =>
      cases Result.ok_injective call
      exact observed.elim
    | inr succeeded =>
      rcases succeeded with ⟨final', output'⟩
      cases Result.ok_injective call
      obtain ⟨records, trace⟩ := observed
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at trace
      obtain ⟨rest, restEq, restLen, decodeRest⟩ := trace.decoded
      obtain ⟨word, narrowed, wordAt⟩ := written_count_word countAt
      let prefixBytes := (writerBytes counted).drop (writerBytes writer).length
      have countEq : writerBytes counted = writerBytes writer ++ prefixBytes := by
        simp only [prefixBytes, writerBytes, write_u32_bytes wordAt, List.map_append, List.drop_left]
      have wordValue : word.val = keys.val.length := by
        simpa only [Slice.len_val] using index32_value narrowed
      refine ⟨counted, records, prefixBytes ++ rest, countAt, trace, by simp only [restEq, countEq, List.append_assoc], ?_⟩
      intro suffix
      have wordRead := writer_u32_fields wordAt (rest ++ suffix)
      have restRead := decodeRest suffix
      simp only [reads, wordValue] at wordRead restRead
      have enough : keys.val.length ≤ (rest.length + suffix.length) / 8 := by
        rw [restLen]
        omega
      simp [reads, readVec, readCount, Bind.bind, StateT.bind, List.append_assoc,
        prefixBytes, wordRead, restRead, enough, guard]

private theorem flag_output {before after : Writer} {b : Bool} (call : before.flag b = Result.ok after) :
    FieldOutput before after readFlag b := by
  refine ⟨[if b then 1 else 0], writer_flag_bytes call, ?_⟩
  cases b <;> intro suffix <;> rfl

private theorem name_output {before after : Writer} {input output : Encoder}
    {keys : Slice U32} {declarations : Bool}
    (call : parse.artifact.decls.write_names before keys input declarations = Result.ok (.Ok (), after, output)) :
    ∃ (counted : Writer) (records : List WireOperand),
      PayloadNameWrites declarations counted input keys.val records after output ∧
      FieldOutput before after (readVec 8 readRow) (records.map wireRow) := by
  obtain ⟨counted, records, bytes, _, writes, writerAt, parsed⟩ := write_payload_names call
  exact ⟨counted, records, writes, bytes, writerAt, parsed⟩

/-- A successful payload write emits both flags, the ordered parameter
operands and the materialized type reference before its kind and identity. -/
theorem write_declaration_header {encoder final : Encoder} {writer output : Writer} {row : env.Decl}
    (call : parse.artifact.decls.write_decl encoder writer row = Result.ok (.Ok (), final, output)) :
    ∃ (unsafeEnd partialEnd namesEnd typeEnd : Writer) (namesEncoder typeEncoder : Encoder)
      (params : List WireOperand) (typeRef : WireOperand) (counted : Writer),
      writer.flag row.unsafe_ = Result.ok unsafeEnd ∧
      unsafeEnd.flag row.«partial» = Result.ok partialEnd ∧
      partialEnd.count (alloc.vec.Vec.len row.params) = Result.ok (.Ok (), counted) ∧
      PayloadNameWrites false counted encoder row.params.val params namesEnd namesEncoder ∧
      namesEncoder.term row.ty = Result.ok (.Ok typeRef, typeEncoder) ∧
      namesEnd.row typeRef = Result.ok typeEnd ∧
      ∃ (emitted : WireBytes), writerBytes typeEnd = writerBytes writer ++ emitted ∧
        ∀ suffix, reads readPayloadHeader (emitted ++ suffix)
          (row.unsafe_, row.«partial», params.map wireRow, wireRow typeRef) suffix := by
  unfold parse.artifact.decls.write_decl at call
  obtain ⟨unsafeEnd, unsafeAt, call⟩ := bind_eq_ok call
  obtain ⟨partialEnd, partialAt, call⟩ := bind_eq_ok call
  obtain ⟨⟨status, namesEnd, namesEncoder⟩, namesAt, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok _ =>
    open_name_write call
    obtain ⟨⟨status, typeEncoder⟩, encoded, call⟩ := bind_eq_ok call
    cases status with
    | Err _ => cases Result.ok_injective call
    | Ok typeRef =>
      open_name_write call
      obtain ⟨typeEnd, typeAt, _⟩ := bind_eq_ok call
      obtain ⟨counted, params, nameBytes, countAt, names, nameOutput, nameRead⟩ := write_payload_names namesAt
      have countEq : (Slice.len row.params.deref) = alloc.vec.Vec.len row.params := by
        apply UScalar.eq_of_val_eq
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [countEq] at countAt
      have names := by simpa only [alloc.vec.Vec.deref, Slice.from_val] using names
      let typeBytes := (writerBytes typeEnd).drop (writerBytes namesEnd).length
      have typeOutput : writerBytes typeEnd = writerBytes namesEnd ++ typeBytes := by
        simp only [typeBytes, writerBytes, write_row_bytes typeAt, List.map_append, List.drop_left]
      let flags : WireBytes := [if row.unsafe_ then 1 else 0, if row.«partial» then 1 else 0]
      refine ⟨unsafeEnd, partialEnd, namesEnd, typeEnd, namesEncoder, typeEncoder, params, typeRef,
        counted, unsafeAt, partialAt, countAt, names, encoded, typeAt, flags ++ nameBytes ++ typeBytes, ?_, ?_⟩
      · rw [typeOutput, nameOutput, writer_flag_bytes partialAt, writer_flag_bytes unsafeAt]
        simp only [flags, List.append_assoc, List.singleton_append]
      · intro suffix
        have tyRead := readRow_of_raw (writer_row_fields typeAt suffix)
        have paramsRead := nameRead (typeBytes ++ suffix)
        simp only [reads] at tyRead paramsRead
        simp only [typeBytes] at paramsRead
        cases unsafeValue : row.unsafe_ <;> cases partialValue : row.«partial» <;>
          simp [reads, readPayloadHeader, readFlag, readByte, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
            flags, unsafeValue, partialValue, List.append_assoc, paramsRead, tyRead, typeBytes]

private theorem regular_hint_tail {before after : Writer} {priority : U32}
    (call : before.u32 priority = Result.ok after) (ref : WireOperand) :
    FieldOutput before after
      ((do
        let n ← readU32
        pure (DefHint.regular n)) >>= fun h => pure (KindRec.definition (wireRow ref) h))
      (.definition (wireRow ref) (.regular priority.val)) := by
  simp only [bind_assoc, pure_bind]
  exact FieldOutput.bind (word_output call) (FieldOutput.pure _)

local macro "write_payload_step " h:ident " as " prop:ident : tactic => `(tactic|
  (obtain ⟨stepWriter, $prop:ident, $h:ident⟩ := bind_eq_ok $h:ident
   open_name_write $h:ident))

local macro "write_payload_count " h:ident " as " prop:ident : tactic => `(tactic|
  (obtain ⟨⟨stepStatus, stepWriter⟩, $prop:ident, $h:ident⟩ := bind_eq_ok $h:ident
   cases stepStatus
   all_goals open_name_write $h:ident
   all_goals try (solve | cases Result.ok_injective $h:ident)))

local macro "write_payload_operand " h:ident " as " operand:ident ", " prop:ident : tactic => `(tactic|
  (obtain ⟨⟨stepStatus, stepEncoder⟩, $prop:ident, $h:ident⟩ := bind_eq_ok $h:ident
   cases stepStatus
   all_goals open_name_write $h:ident
   all_goals try (solve | cases Result.ok_injective $h:ident)
   rename_i $operand:ident))

local macro "write_payload_vector " h:ident " as " prop:ident : tactic => `(tactic|
  (obtain ⟨⟨stepStatus, stepWriter, stepEncoder⟩, $prop:ident, $h:ident⟩ := bind_eq_ok $h:ident
   cases stepStatus
   all_goals open_name_write $h:ident
   all_goals try (solve | cases Result.ok_injective $h:ident)))

/-- A successful write extends the syntax tables when its encoder is in section mode. -/
def SectionGrowth (before after : Encoder) : Prop :=
  before.addresses = none → EncoderTextsDecode before → EncoderTableGrowth before after

theorem SectionGrowth.refl (encoder : Encoder) : SectionGrowth encoder encoder :=
  fun mode _ => EncoderTableGrowth.refl mode

theorem SectionGrowth.trans {before middle after : Encoder}
    (first : SectionGrowth before middle) (rest : SectionGrowth middle after) :
    SectionGrowth before after := by
  intro mode utf8
  have prefixGrowth := first mode utf8
  exact prefixGrowth.trans (rest prefixGrowth.2.1 (utf8.of_growth prefixGrowth))

theorem SectionGrowth.name {before after : Encoder} {key : U32} {ref : WireOperand}
    (call : before.name key = Result.ok (.Ok ref, after)) : SectionGrowth before after :=
  fun mode utf8 => name_table_growth mode utf8 call

private theorem SectionGrowth.level {before after : Encoder} {key : U32} {ref : WireOperand}
    (call : before.level key = Result.ok (.Ok ref, after)) : SectionGrowth before after :=
  fun mode utf8 => level_table_growth mode utf8 call

private theorem SectionGrowth.term {before after : Encoder} {key : U32} {ref : WireOperand}
    (call : before.term key = Result.ok (.Ok ref, after)) : SectionGrowth before after :=
  fun mode utf8 => term_table_growth mode utf8 call

private theorem SectionGrowth.decl {before after : Encoder} {key : U32} {ref : WireOperand}
    (call : before.declaration key = Result.ok (.Ok ref, after)) : SectionGrowth before after :=
  fun mode _ => declaration_table_growth mode call

private theorem PayloadNameWrites.growth {declarations : Bool} {before after : Encoder}
    {start finish : Writer} {keys : List U32} {refs : List WireOperand}
    (writes : PayloadNameWrites declarations start before keys refs finish after) :
    SectionGrowth before after := by
  induction writes with
  | nil => exact .refl _
  | cons selected _ _ ih =>
    cases declarations
    · exact (SectionGrowth.name selected).trans ih
    · exact (SectionGrowth.decl selected).trans ih

private theorem write_names_growth {declarations : Bool} {before after : Encoder}
    {start finish : Writer} {keys : Slice U32}
    (writes : parse.artifact.decls.write_names start keys before declarations = Result.ok (.Ok (), finish, after)) :
    SectionGrowth before after := by
  obtain ⟨_, _, _, _, trace, _, _⟩ := write_payload_names writes
  exact trace.growth

private theorem RuleWrites.growth {before after : Encoder} {start finish : Writer} {rules : List env.Rule}
    (writes : RuleWrites before start rules after finish) : SectionGrowth before after := by
  induction writes with
  | nil => exact .refl _
  | cons ctor _ _ rhs _ _ ih =>
    exact (SectionGrowth.decl ctor).trans ((SectionGrowth.term rhs).trans ih)

local macro "write_payload_operand_state " h:ident " as " operand:ident ", " prop:ident
    ", " next:ident : tactic => `(tactic|
  (obtain ⟨⟨stepStatus, $next:ident⟩, $prop:ident, $h:ident⟩ := bind_eq_ok $h:ident
   cases stepStatus
   all_goals open_name_write $h:ident
   all_goals try (solve | cases Result.ok_injective $h:ident)
   rename_i $operand:ident))

private theorem strToUTF8_of_as_str {native : String} {text : Str}
    (asStr : alloc.string.String.as_str native = Result.ok text) :
    Leap.EndStatement.strToUTF8? text = some native := by
  change StdModel.strOfString native = Result.ok text at asStr
  unfold StdModel.strOfString at asStr
  dsimp only at asStr
  split at asStr
  · cases Result.ok_injective asStr
    unfold Leap.EndStatement.strToUTF8?
    have hRound : String.fromUTF8? native.toByteArray = some native := by
      simp [String.fromUTF8?, native.isValidUTF8]
    rw [← hRound]
    congr 1
    apply ByteArray.ext
    apply Array.ext'
    simp only [Slice.from_val, Array.toList_map, List.map_map]
    rw [Leap.Refinement.Terms.byteArray_toList_eq_data_toList]
    conv_rhs => rw [← List.map_id native.toByteArray.data.toList]
    apply List.map_congr_left
    intro b _
    change UInt8.ofNat b.toNat = b
    exact UInt8.ofNat_toNat
  · simp at asStr

private theorem payloadQuotKindRead_of_as_str {native : String} {text : Str} {q : QuotKind}
    (asStr : alloc.string.String.as_str native = Result.ok text)
    (utf8 : Leap.EndStatement.strToUTF8? text = some (quotientText q)) :
    PayloadQuotKindRead q native := by
  have same := Option.some.inj ((strToUTF8_of_as_str asStr).symm.trans utf8)
  cases q <;> exact same

theorem option_as_deref_arc_identity {o : Option (alloc.sync.Arc env.Identity)}
    {derefed : Option env.Identity}
    (h : core.option.Option.as_deref (core.ops.deref.DerefArc env.Identity) o = Result.ok derefed) :
    derefed = o.map alloc.sync.Arc.deref := by
  unfold core.option.Option.as_deref at h
  cases o with
  | none => exact (Result.ok_injective h).symm
  | some x =>
    simp only [bind_ok] at h
    exact (Result.ok_injective h).symm

/-- Every constructor and operand of a written `KindRec` comes from the actual
encoder calls at the declaration's kind dispatch. -/
def PayloadKindWritten (before after : Encoder) (kind : env.Kind) (wire : KindRec) : Prop :=
  match kind with
  | .Axiom => after = before ∧ wire = .axiom
  | .Definition value hints =>
    ∃ ref, before.term value = Result.ok (.Ok ref, after) ∧
      ∃ hintRec, PayloadHintRead hintRec hints ∧ wire = .definition (wireRow ref) hintRec
  | .Opaque => after = before ∧ wire = .opaque
  | .Inductive params indices ctors recursive nested all result index
      isImp isK hasProj hasEta hasLarge =>
    ∃ (w₁ w₂ w₃ w₄ : Writer) (e₁ e₂ e₃ : Encoder)
        (ctorRefs allRefs : List WireOperand) (resultRef indexRef : WireOperand),
      PayloadNameWrites true w₁ before ctors.val ctorRefs w₂ e₁ ∧
      PayloadNameWrites true w₃ e₁ all.val allRefs w₄ e₂ ∧
      e₂.level result = Result.ok (.Ok resultRef, e₃) ∧
      e₃.level index = Result.ok (.Ok indexRef, after) ∧
      wire = .inductive params.val indices.val (ctorRefs.map wireRow) recursive
        nested.val (allRefs.map wireRow) (wireRow resultRef) (wireRow indexRef)
        isImp isK hasProj hasEta hasLarge
  | .Constructor owner params fields =>
    ∃ ownerRef, before.declaration owner = Result.ok (.Ok ownerRef, after) ∧
      wire = .ctor (wireRow ownerRef) params.val fields.val
  | .Recursor params indices motives minors rules k owner =>
    ∃ ownerRef ownerEncoder records,
      before.declaration owner = Result.ok (.Ok ownerRef, ownerEncoder) ∧
      RuleOperandsWritten ownerEncoder rules.val records after ∧
      wire = .recursor params.val indices.val motives.val minors.val k (wireRow ownerRef) records
  | .Quot native =>
    after = before ∧ ∃ q, PayloadQuotKindRead q native ∧ wire = .quotient q

/-- Every constructor and operand of a written `IdentityRec` comes from the actual
encoder calls at the declaration's identity dispatch. -/
def PayloadIdentityWritten (before after : Encoder) (id : Option (alloc.sync.Arc env.Identity))
    (wire : IdentityRec) : Prop :=
  match id with
  | none => after = before ∧ wire = .absent
  | some arcId =>
    match alloc.sync.Arc.deref arcId with
    | .Body value false =>
      ∃ ref, before.term value = Result.ok (.Ok ref, after) ∧ wire = .opaqueBody (wireRow ref)
    | .Body _ true => False
    | .Theorem fingerprint =>
      after = before ∧ wire = .theoremFingerprint fingerprint.val
    | .Inductive params indices ctors all nested recursive unsafeFlag
        isImp isK hasProj hasEta hasLarge =>
      ∃ (w₁ w₂ w₃ w₄ : Writer) (e₁ : Encoder) (ctorRefs allRefs : List WireOperand),
        PayloadNameWrites true w₁ before ctors.val ctorRefs w₂ e₁ ∧
        PayloadNameWrites true w₃ e₁ all.val allRefs w₄ after ∧
        wire = .former params.val indices.val (ctorRefs.map wireRow) (allRefs.map wireRow)
          nested.val recursive unsafeFlag isImp isK hasProj hasEta hasLarge
    | .Constructor owner params fields unsafeFlag =>
      ∃ ownerRef, before.declaration owner = Result.ok (.Ok ownerRef, after) ∧
        wire = .ctor (wireRow ownerRef) params.val fields.val unsafeFlag

/-- A recursor's wire payload comes from the actual owner operand and its
stored rules in order, at the encoder returned from the type write. -/
def PayloadRecursorWritten (before after : Encoder) (kind : env.Kind) (wire : KindRec) : Prop :=
  match kind with
  | .Recursor params indices motives minors rules k owner =>
    ∃ ownerRef ownerEncoder records,
      before.declaration owner = Result.ok (.Ok ownerRef, ownerEncoder) ∧
      RuleOperandsWritten ownerEncoder rules.val records after ∧
      wire = .recursor params.val indices.val motives.val minors.val k (wireRow ownerRef) records
  | _ => True

/-- Every declaration header, kind and identity operand uses the encoders at
their actual writes. -/
def PayloadFieldsWritten (encoder finalEncoder : Encoder) (row : env.Decl) (record : PayloadRec) : Prop :=
  record.unsafeFlag = row.unsafe_ ∧ record.partialFlag = row.«partial» ∧
  ∃ (counted namesEnd : Writer) (namesEncoder typeEncoder : Encoder)
      (params : List WireOperand) (typeRef : WireOperand),
    PayloadNameWrites false counted encoder row.params.val params namesEnd namesEncoder ∧
    namesEncoder.term row.ty = Result.ok (.Ok typeRef, typeEncoder) ∧
    record.params = params.map wireRow ∧ record.ty = wireRow typeRef ∧
    ∃ kindEncoder,
      PayloadKindWritten typeEncoder kindEncoder row.kind record.kind ∧
      PayloadIdentityWritten kindEncoder finalEncoder row.identity record.identity

private theorem payload_header_output {writer afterUnsafe afterPartial afterParams typeEnd : Writer}
    {unsafeFlag partialFlag : Bool} {params : List WireRow} {typeRef : parse.artifact.wire.Row}
    (unsafeAt : writer.flag unsafeFlag = Result.ok afterUnsafe)
    (partialAt : afterUnsafe.flag partialFlag = Result.ok afterPartial)
    (parameterOutput : FieldOutput afterPartial afterParams (readVec 8 readRow) params)
    (typeAt : afterParams.row typeRef = Result.ok typeEnd) :
    FieldOutput writer typeEnd readPayloadHeader (unsafeFlag, partialFlag, params, wireRow typeRef) := by
  unfold readPayloadHeader
  apply FieldOutput.bind (flag_output unsafeAt)
  apply FieldOutput.bind (flag_output partialAt)
  apply FieldOutput.bind parameterOutput
  apply FieldOutput.bind (row_output typeAt)
  exact FieldOutput.pure _

private abbrev PayloadKindWriteReturn :=
  (Encoder × Writer) ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × Encoder × Writer)

private noncomputable def writePayloadKind (namesEncoder typed : Encoder) (start : Writer)
    (decl : env.Decl) : Result PayloadKindWriteReturn := do
  match decl.kind with
  | env.Kind.Axiom =>
    do
    let writer5 ← parse.artifact.wire.Writer.byte start 0#u8
    Result.ok (Sum.inl (typed, writer5))
  | env.Kind.Definition value hints =>
    do
    let writer5 ← parse.artifact.wire.Writer.byte start 1#u8
    let (r2, encoder3) ← parse.artifact.arena.Encoder.term typed value
    match r2 with
    | core.result.Result.Ok val1 =>
      let writer6 ← parse.artifact.wire.Writer.row writer5 val1
      match hints with
      | env.Hints.Opaque =>
        let writer7 ← parse.artifact.wire.Writer.byte writer6 0#u8
        Result.ok (Sum.inl (encoder3, writer7))
      | env.Hints.Abbrev =>
        let writer7 ← parse.artifact.wire.Writer.byte writer6 1#u8
        Result.ok (Sum.inl (encoder3, writer7))
      | env.Hints.Regular priority =>
        let writer7 ← parse.artifact.wire.Writer.byte writer6 2#u8
        let writer8 ← parse.artifact.wire.Writer.u32 writer7 priority
        Result.ok (Sum.inl (encoder3, writer8))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, encoder3, writer5))
  | env.Kind.Opaque =>
    do
    let writer5 ← parse.artifact.wire.Writer.byte start 2#u8
    Result.ok (Sum.inl (typed, writer5))
  | env.Kind.Inductive params indices ctors recursive nested
    all result index is_impredicative is_k has_projections has_eta has_large_elim =>
    do
    let writer5 ← parse.artifact.wire.Writer.byte start 3#u8
    let (r2, writer6) ← parse.artifact.wire.Writer.count writer5 params
    match r2 with
    | core.result.Result.Ok _ =>
      let (r3, writer7) ←
        parse.artifact.wire.Writer.count writer6 indices
      match r3 with
      | core.result.Result.Ok _ =>
        let s2 := alloc.vec.Vec.deref ctors
        let (r4, writer8, encoder3) ←
          parse.artifact.decls.write_names writer7 s2 typed true
        match r4 with
        | core.result.Result.Ok _ =>
          let writer9 ← parse.artifact.wire.Writer.flag writer8 recursive
          let (r5, writer10) ←
            parse.artifact.wire.Writer.count writer9 nested
          match r5 with
          | core.result.Result.Ok _ =>
            let s3 := alloc.vec.Vec.deref all
            let (r6, writer11, encoder4) ←
              parse.artifact.decls.write_names writer10 s3 encoder3 true
            match r6 with
            | core.result.Result.Ok _ =>
              let (r7, encoder5) ←
                parse.artifact.arena.Encoder.level encoder4 result
              match r7 with
              | core.result.Result.Ok val1 =>
                let writer12 ←
                  parse.artifact.wire.Writer.row writer11 val1
                let (r8, encoder6) ←
                  parse.artifact.arena.Encoder.level encoder5 index
                match r8 with
                | core.result.Result.Ok val2 =>
                  let writer13 ←
                    parse.artifact.wire.Writer.row writer12 val2
                  let writer14 ←
                    parse.artifact.wire.Writer.flag writer13 is_impredicative
                  let writer15 ←
                    parse.artifact.wire.Writer.flag writer14 is_k
                  let writer16 ←
                    parse.artifact.wire.Writer.flag writer15 has_projections
                  let writer17 ←
                    parse.artifact.wire.Writer.flag writer16 has_eta
                  let writer18 ←
                    parse.artifact.wire.Writer.flag writer17 has_large_elim
                  Result.ok (Sum.inl (encoder6, writer18))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr (core.result.Result.Err e, encoder6,
                    writer12))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (core.result.Result.Err e, encoder5,
                  writer11))
            | core.result.Result.Err _ =>
              Result.ok (Sum.inr (r6, encoder4, writer11))
          | core.result.Result.Err _ =>
            Result.ok (Sum.inr (r5, encoder3, writer10))
        | core.result.Result.Err _ =>
          Result.ok (Sum.inr (r4, encoder3, writer8))
      | core.result.Result.Err _ => Result.ok (Sum.inr (r3, typed, writer7))
    | core.result.Result.Err _ => Result.ok (Sum.inr (r2, typed, writer6))
  | env.Kind.Constructor induct params fields =>
    do
    let writer5 ← parse.artifact.wire.Writer.byte start 4#u8
    let (r2, encoder3) ←
      parse.artifact.arena.Encoder.declaration typed induct
    match r2 with
    | core.result.Result.Ok val1 =>
      let writer6 ← parse.artifact.wire.Writer.row writer5 val1
      let (r3, writer7) ← parse.artifact.wire.Writer.count writer6 params
      match r3 with
      | core.result.Result.Ok _ =>
        let (r4, writer8) ←
          parse.artifact.wire.Writer.count writer7 fields
        match r4 with
        | core.result.Result.Ok _ => Result.ok (Sum.inl (encoder3, writer8))
        | core.result.Result.Err _ =>
          Result.ok (Sum.inr (r4, encoder3, writer8))
      | core.result.Result.Err _ => Result.ok (Sum.inr (r3, encoder3, writer7))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, encoder3, writer5))
  | env.Kind.Recursor params indices motives minors rules k induct =>
    do
    let writer5 ← parse.artifact.wire.Writer.byte start 5#u8
    let (r2, writer6) ← parse.artifact.wire.Writer.count writer5 params
    match r2 with
    | core.result.Result.Ok _ =>
      let (r3, writer7) ←
        parse.artifact.wire.Writer.count writer6 indices
      match r3 with
      | core.result.Result.Ok _ =>
        let (r4, writer8) ←
          parse.artifact.wire.Writer.count writer7 motives
        match r4 with
        | core.result.Result.Ok _ =>
          let (r5, writer9) ←
            parse.artifact.wire.Writer.count writer8 minors
          match r5 with
          | core.result.Result.Ok _ =>
            let writer10 ← parse.artifact.wire.Writer.flag writer9 k
            let (r6, encoder3) ←
              parse.artifact.arena.Encoder.declaration typed induct
            match r6 with
            | core.result.Result.Ok val1 =>
              let writer11 ← parse.artifact.wire.Writer.row writer10 val1
              let i := alloc.vec.Vec.len rules
              let (r7, writer12) ←
                parse.artifact.wire.Writer.count writer11 i
              match r7 with
              | core.result.Result.Ok _ =>
                let s2 : _root_.Sum ((core.result.Result Unit
                  (error_ast.Error error.Diagnostic)) ×
                  parse.artifact.arena.Encoder ×
                  parse.artifact.wire.Writer)
                  (parse.artifact.arena.Encoder ×
                  parse.artifact.wire.Writer) ←
                  parse.artifact.decls.write_decl_loop encoder3 writer12
                    decl.name decl.params decl.ty params indices motives
                    minors rules k induct decl.unsafe_ decl.partial
                    decl.identity 0#usize namesEncoder.input typed.input
                match s2 with
                | Sum.inl t => Result.ok (Sum.inr t)
                | Sum.inr p => Result.ok (Sum.inl p)
              | core.result.Result.Err _ =>
                Result.ok (Sum.inr (r7, encoder3, writer12))
            | core.result.Result.Err e =>
              Result.ok (Sum.inr (core.result.Result.Err e, encoder3, writer10))
          | core.result.Result.Err _ =>
            Result.ok (Sum.inr (r5, typed, writer9))
        | core.result.Result.Err _ =>
          Result.ok (Sum.inr (r4, typed, writer8))
      | core.result.Result.Err _ => Result.ok (Sum.inr (r3, typed, writer7))
    | core.result.Result.Err _ => Result.ok (Sum.inr (r2, typed, writer6))
  | env.Kind.Quot kind =>
    do
    let writer5 ← parse.artifact.wire.Writer.byte start 6#u8
    let s2 ← alloc.string.String.as_str kind
    let s3 ← core.str.Str.as_bytes s2
    let (r2, writer6) ← parse.artifact.wire.Writer.blob writer5 s3
    match r2 with
    | core.result.Result.Ok _ => Result.ok (Sum.inl (typed, writer6))
    | core.result.Result.Err _ => Result.ok (Sum.inr (r2, typed, writer6))

private theorem write_payload_kind_no_early_success
    {namesEncoder typed final : Encoder} {writer output : Writer} {row : env.Decl}
    (kindAt : writePayloadKind namesEncoder typed writer row = Result.ok (.inr (.Ok (), final, output))) : False := by
  unfold writePayloadKind at kindAt
  cases hkind : row.kind <;> rw [hkind] at kindAt
  case Axiom =>
    write_payload_step kindAt as tagAt
    cases Result.ok_injective kindAt
  case Definition value hints =>
    write_payload_step kindAt as tagAt
    write_payload_operand kindAt as ref, valueAt
    write_payload_step kindAt as bodyAt
    cases hints with
    | Opaque =>
      write_payload_step kindAt as hintAt
      cases Result.ok_injective kindAt
    | Abbrev =>
      write_payload_step kindAt as hintAt
      cases Result.ok_injective kindAt
    | Regular priority =>
      write_payload_step kindAt as hintAt
      write_payload_step kindAt as priorityAt
      cases Result.ok_injective kindAt
  case Opaque =>
    write_payload_step kindAt as tagAt
    cases Result.ok_injective kindAt
  case Inductive params indices ctors recursive nested all result index
      isImpred isK hasProj hasEta hasLarge =>
    write_payload_step kindAt as tagAt
    write_payload_count kindAt as paramsAt
    write_payload_count kindAt as indicesAt
    write_payload_vector kindAt as ctorsAt
    write_payload_step kindAt as recursiveAt
    write_payload_count kindAt as nestedAt
    write_payload_vector kindAt as allAt
    write_payload_operand kindAt as resultRef, resultValue
    write_payload_step kindAt as resultAt
    write_payload_operand kindAt as indexRef, indexValue
    write_payload_step kindAt as indexAt
    write_payload_step kindAt as isImpredAt
    write_payload_step kindAt as isKAt
    write_payload_step kindAt as hasProjAt
    write_payload_step kindAt as hasEtaAt
    write_payload_step kindAt as hasLargeAt
    cases Result.ok_injective kindAt
  case Constructor owner params fields =>
    write_payload_step kindAt as tagAt
    write_payload_operand kindAt as ownerRef, ownerValue
    write_payload_step kindAt as ownerAt
    write_payload_count kindAt as paramsAt
    write_payload_count kindAt as fieldsAt
  case Recursor params indices motives minors rules k owner =>
    write_payload_step kindAt as tagAt
    write_payload_count kindAt as paramsAt
    write_payload_count kindAt as indicesAt
    write_payload_count kindAt as motivesAt
    write_payload_count kindAt as minorsAt
    write_payload_step kindAt as kAt
    write_payload_operand kindAt as ownerRef, ownerValue
    write_payload_step kindAt as ownerAt
    write_payload_count kindAt as countAt
    obtain ⟨ret, loopAt, kindAt⟩ := bind_eq_ok kindAt
    cases ret with
    | inr completed => cases Result.ok_injective kindAt
    | inl stopped =>
      cases Result.ok_injective kindAt
      exact write_rule_loop_no_early_success loopAt
  case Quot native =>
    write_payload_step kindAt as tagAt
    obtain ⟨text, textAt, kindAt⟩ := bind_eq_ok kindAt
    obtain ⟨bytes, bytesAt, kindAt⟩ := bind_eq_ok kindAt
    write_payload_count kindAt as blobAt

private theorem write_payload_kind_decoded
    {namesEncoder typed input : Encoder} {typeEnd start : Writer} {row : env.Decl}
    (canonical : ∀ native text, row.kind = .Quot native →
      alloc.string.String.as_str native = Result.ok text →
      ∃ q, Leap.EndStatement.strToUTF8? text = some (quotientText q))
    (kindAt : writePayloadKind namesEncoder typed typeEnd row = Result.ok (.inl (input, start))) :
    ∃ rec, FieldOutput typeEnd start readKind rec ∧ SectionGrowth typed input ∧
      PayloadKindWritten typed input row.kind rec := by
  unfold writePayloadKind at kindAt
  cases hkind : row.kind <;> rw [hkind] at kindAt
  case Axiom =>
    write_payload_step kindAt as tagAt
    cases Result.ok_injective kindAt
    refine ⟨.axiom, ?_, .refl _, rfl, rfl⟩
    unfold readKind
    apply FieldOutput.bind (byte_output tagAt)
    exact FieldOutput.pure _
  case Definition value hints =>
    write_payload_step kindAt as tagAt
    write_payload_operand kindAt as ref, valueAt
    write_payload_step kindAt as bodyAt
    cases hints with
    | Opaque =>
      open_name_write kindAt
      write_payload_step kindAt as hintAt
      cases Result.ok_injective kindAt
      refine ⟨.definition (wireRow ref) .opaque, ?_, SectionGrowth.term valueAt,
        ref, valueAt, .opaque, trivial, rfl⟩
      unfold readKind readHint
      apply FieldOutput.bind (byte_output tagAt)
      apply FieldOutput.bind (row_output bodyAt)
      simp only [bind_assoc]
      apply FieldOutput.bind (byte_output hintAt)
      exact FieldOutput.pure _
    | Abbrev =>
      open_name_write kindAt
      write_payload_step kindAt as hintAt
      cases Result.ok_injective kindAt
      refine ⟨.definition (wireRow ref) .abbrev, ?_, SectionGrowth.term valueAt,
        ref, valueAt, .abbrev, trivial, rfl⟩
      unfold readKind readHint
      apply FieldOutput.bind (byte_output tagAt)
      apply FieldOutput.bind (row_output bodyAt)
      simp only [bind_assoc]
      apply FieldOutput.bind (byte_output hintAt)
      exact FieldOutput.pure _
    | Regular priority =>
      open_name_write kindAt
      write_payload_step kindAt as hintAt
      write_payload_step kindAt as priorityAt
      cases Result.ok_injective kindAt
      refine ⟨.definition (wireRow ref) (.regular priority.val), ?_, SectionGrowth.term valueAt,
        ref, valueAt, .regular priority.val, rfl, rfl⟩
      unfold readKind readHint
      apply FieldOutput.bind (byte_output tagAt)
      apply FieldOutput.bind (row_output bodyAt)
      simp only [bind_assoc]
      apply FieldOutput.bind (byte_output hintAt)
      exact regular_hint_tail priorityAt ref
  case Opaque =>
    write_payload_step kindAt as tagAt
    cases Result.ok_injective kindAt
    refine ⟨.opaque, ?_, .refl _, rfl, rfl⟩
    unfold readKind
    apply FieldOutput.bind (byte_output tagAt)
    exact FieldOutput.pure _
  case Inductive params indices ctors recursive nested all result index
      isImp isK hasProj hasEta hasLarge =>
    write_payload_step kindAt as tagAt
    write_payload_count kindAt as paramsAt
    write_payload_count kindAt as indicesAt
    write_payload_vector kindAt as ctorsAt
    write_payload_step kindAt as recursiveAt
    write_payload_count kindAt as nestedAt
    write_payload_vector kindAt as allAt
    write_payload_operand kindAt as resultRef, resultValue
    write_payload_step kindAt as resultAt
    write_payload_operand kindAt as indexRef, indexValue
    write_payload_step kindAt as indexAt
    write_payload_step kindAt as isImpAt
    write_payload_step kindAt as isKAt
    write_payload_step kindAt as hasProjAt
    write_payload_step kindAt as hasEtaAt
    write_payload_step kindAt as hasLargeAt
    cases Result.ok_injective kindAt
    obtain ⟨_, ctors, ctorWrites, ctorWire⟩ := name_output ctorsAt
    obtain ⟨_, all, allWrites, allWire⟩ := name_output allAt
    refine ⟨.inductive params.val indices.val (ctors.map wireRow) recursive nested.val
      (all.map wireRow) (wireRow resultRef) (wireRow indexRef)
      isImp isK hasProj hasEta hasLarge, ?_,
      (write_names_growth ctorsAt).trans ((write_names_growth allAt).trans
        ((SectionGrowth.level resultValue).trans (SectionGrowth.level indexValue))),
      _, _, _, _, _, _, _, ctors, all, resultRef, indexRef,
      by simpa only [alloc.vec.Vec.deref, Slice.from_val] using ctorWrites,
      by simpa only [alloc.vec.Vec.deref, Slice.from_val] using allWrites,
      resultValue, indexValue, rfl⟩
    unfold readKind
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (count_output paramsAt)
    apply FieldOutput.bind (count_output indicesAt)
    apply FieldOutput.bind ctorWire
    apply FieldOutput.bind (flag_output recursiveAt)
    apply FieldOutput.bind (count_output nestedAt)
    apply FieldOutput.bind allWire
    apply FieldOutput.bind (row_output resultAt)
    apply FieldOutput.bind (row_output indexAt)
    apply FieldOutput.bind (flag_output isImpAt)
    apply FieldOutput.bind (flag_output isKAt)
    apply FieldOutput.bind (flag_output hasProjAt)
    apply FieldOutput.bind (flag_output hasEtaAt)
    apply FieldOutput.bind (flag_output hasLargeAt)
    exact FieldOutput.pure _
  case Constructor owner params fields =>
    write_payload_step kindAt as tagAt
    write_payload_operand kindAt as ownerRef, ownerValue
    write_payload_step kindAt as ownerAt
    write_payload_count kindAt as paramsAt
    write_payload_count kindAt as fieldsAt
    cases Result.ok_injective kindAt
    refine ⟨.ctor (wireRow ownerRef) params.val fields.val, ?_, SectionGrowth.decl ownerValue,
      ownerRef, ownerValue, rfl⟩
    unfold readKind
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output ownerAt)
    apply FieldOutput.bind (count_output paramsAt)
    apply FieldOutput.bind (count_output fieldsAt)
    exact FieldOutput.pure _
  case Recursor params indices motives minors rules k owner =>
    write_payload_step kindAt as tagAt
    write_payload_count kindAt as paramsAt
    write_payload_count kindAt as indicesAt
    write_payload_count kindAt as motivesAt
    write_payload_count kindAt as minorsAt
    write_payload_step kindAt as kAt
    write_payload_operand kindAt as ownerRef, ownerValue
    write_payload_step kindAt as ownerAt
    write_payload_count kindAt as countAt
    obtain ⟨ret, loopAt, kindAt⟩ := bind_eq_ok kindAt
    cases ret with
    | inl stopped => cases Result.ok_injective kindAt
    | inr completed =>
      rcases completed with ⟨_, _⟩
      cases Result.ok_injective kindAt
      obtain ⟨records, emitted, appended, len, operands, parsed⟩ := (write_rule_payloads loopAt).decoded
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at len operands parsed
      have ruleWire := counted_output (minWidth := 20) (field := fun n => readMany n readRule)
        (by decide) countAt (by rw [len, alloc.vec.Vec.len_val, Nat.mul_comm]) appended (by
          simpa only [alloc.vec.Vec.len_val] using parsed)
      refine ⟨.recursor params.val indices.val motives.val minors.val k (wireRow ownerRef) records, ?_,
        (SectionGrowth.decl ownerValue).trans (write_rule_payloads loopAt).growth, ?_⟩
      · unfold readKind
        apply FieldOutput.bind (byte_output tagAt)
        apply FieldOutput.bind (count_output paramsAt)
        apply FieldOutput.bind (count_output indicesAt)
        apply FieldOutput.bind (count_output motivesAt)
        apply FieldOutput.bind (count_output minorsAt)
        apply FieldOutput.bind (flag_output kAt)
        apply FieldOutput.bind (row_output ownerAt)
        apply FieldOutput.bind ruleWire
        exact FieldOutput.pure _
      · exact ⟨ownerRef, _, records, ownerValue, operands, rfl⟩
  case Quot native =>
    write_payload_step kindAt as tagAt
    obtain ⟨text, textAt, kindAt⟩ := bind_eq_ok kindAt
    obtain ⟨bytes, bytesAt, kindAt⟩ := bind_eq_ok kindAt
    write_payload_count kindAt as blobAt
    cases Result.ok_injective kindAt
    have same : bytes = text := by exact (Result.ok_injective bytesAt).symm
    subst bytes
    obtain ⟨q, encoded⟩ := canonical native text hkind textAt
    have parsed := text_output blobAt encoded
    refine ⟨.quotient q, ?_, .refl _, rfl, q, payloadQuotKindRead_of_as_str textAt encoded, rfl⟩
    unfold readKind readQuotKind
    apply FieldOutput.bind (byte_output tagAt)
    simp only [bind_assoc]
    apply FieldOutput.bind parsed
    cases q <;> exact FieldOutput.pure _

-- The accepted result is nested through the writer's kind and identity dispatch.
theorem write_declaration_payload_decoded {encoder final : Encoder} {writer output : Writer} {row : env.Decl}
    (canonical : ∀ native text, row.kind = .Quot native →
      alloc.string.String.as_str native = Result.ok text →
      ∃ q, Leap.EndStatement.strToUTF8? text = some (quotientText q))
    (call : parse.artifact.decls.write_decl encoder writer row = Result.ok (.Ok (), final, output)) :
    ∃ (rec : PayloadRec) (emitted : WireBytes),
      writerBytes output = writerBytes writer ++ emitted ∧
      SectionGrowth encoder final ∧ PayloadFieldsWritten encoder final row rec ∧
      ∀ suffix, reads readPayload (emitted ++ suffix) rec suffix := by
  unfold parse.artifact.decls.write_decl at call
  write_payload_step call as unsafeAt
  write_payload_step call as partialAt
  write_payload_vector call as paramsAt
  write_payload_operand_state call as typeRef, typeRefAt, typed
  have headerGrowth : SectionGrowth encoder typed :=
    (write_names_growth paramsAt).trans (SectionGrowth.term typeRefAt)
  obtain ⟨typeEnd, typeAt, call⟩ := bind_eq_ok call
  obtain ⟨counted, params, namesBytes, _, paramWrites, paramAppend, paramRead⟩ := write_payload_names paramsAt
  have parameterOutput : FieldOutput _ _ (readVec 8 readRow) (params.map wireRow) :=
    ⟨namesBytes, paramAppend, paramRead⟩
  have header := payload_header_output unsafeAt partialAt parameterOutput typeAt
  obtain ⟨encoded, kindAt, call⟩ := bind_eq_ok call
  cases encoded with
  | inr stopped =>
    cases Result.ok_injective call
    exact (write_payload_kind_no_early_success kindAt).elim
  | inl done =>
    rcases done with ⟨input, start⟩
    have kindOutput := write_payload_kind_decoded canonical kindAt
    open_name_write call
    obtain ⟨id, identityAt, call⟩ := bind_eq_ok call
    have idEq := option_as_deref_arc_identity identityAt
    have outputAt : ∃ rec, FieldOutput start output readIdentity rec ∧ SectionGrowth input final ∧
        PayloadIdentityWritten input final row.identity rec := by
      cases hRowId : row.identity with
      | none =>
        rw [hRowId] at idEq
        simp only [Option.map_none] at idEq
        subst id
        open_name_write call
        write_payload_step call as tagAt
        cases Result.ok_injective call
        refine ⟨.absent, ?_, .refl _, rfl, rfl⟩
        unfold readIdentity
        apply FieldOutput.bind (byte_output tagAt)
        exact FieldOutput.pure _
      | some arcId =>
        rw [hRowId] at idEq
        simp only [Option.map_some] at idEq
        subst id
        cases hDeref : alloc.sync.Arc.deref arcId with
        | Body value theoremFlag =>
          rw [hDeref] at call
          open_name_write call
          cases theoremFlag with
          | true =>
            simp only [↓reduceIte] at call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at call
            write_payload_step call as tagAt
            write_payload_operand call as ref, refAt
            write_payload_step call as rowAt
            cases Result.ok_injective call
            refine ⟨.opaqueBody (wireRow ref), ?_, SectionGrowth.term refAt,
              by simp only [PayloadIdentityWritten, hDeref]; exact ⟨ref, refAt, rfl⟩⟩
            unfold readIdentity
            apply FieldOutput.bind (byte_output tagAt)
            apply FieldOutput.bind (row_output rowAt)
            exact FieldOutput.pure _
        | Theorem fingerprint =>
          rw [hDeref] at call
          open_name_write call
          write_payload_step call as tagAt
          obtain ⟨bytes, appended, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          let data := Array.to_slice (core.num.U128.to_le_bytes fingerprint)
          have raw := raw_output (after := ⟨bytes⟩) appended
          have size : data.val.length = 16 := by simp [data, Array.to_slice, Slice.from_val]
          change FieldOutput _ _ (takeBytes data.val.length) (data.val.map _) at raw
          rw [size] at raw
          have fpVal : leValue (data.val.map (fun b => UInt8.ofNat b.val)) = fingerprint.val := by
            simpa only [data, Array.to_slice, Slice.from_val] using u128_to_le_bytes_val fingerprint
          refine ⟨.theoremFingerprint fingerprint.val, ?_, .refl _,
            by simp [PayloadIdentityWritten, hDeref]⟩
          unfold readIdentity
          apply FieldOutput.bind (byte_output tagAt)
          apply FieldOutput.bind raw
          rw [fpVal]
          exact FieldOutput.pure _
        | Inductive params indices ctors all nested recursive unsafeFlag
            isImp isK hasProj hasEta hasLarge =>
          rw [hDeref] at call
          open_name_write call
          write_payload_step call as tagAt
          write_payload_count call as paramsAt
          write_payload_count call as indicesAt
          write_payload_vector call as ctorsAt
          write_payload_vector call as allAt
          write_payload_count call as nestedAt
          write_payload_step call as recursiveAt
          write_payload_step call as unsafeFlagAt
          write_payload_step call as isImpAt
          write_payload_step call as isKAt
          write_payload_step call as hasProjAt
          write_payload_step call as hasEtaAt
          write_payload_step call as hasLargeAt
          cases Result.ok_injective call
          obtain ⟨_, ctorRefs, ctorWrites, ctorWire⟩ := name_output ctorsAt
          obtain ⟨_, allRefs, allWrites, allWire⟩ := name_output allAt
          refine ⟨.former params.val indices.val (ctorRefs.map wireRow) (allRefs.map wireRow)
            nested.val recursive unsafeFlag isImp isK hasProj hasEta hasLarge, ?_,
            (write_names_growth ctorsAt).trans (write_names_growth allAt),
            by
              simp only [PayloadIdentityWritten, hDeref]
              exact ⟨_, _, _, _, _, ctorRefs, allRefs,
                by simpa only [alloc.vec.Vec.deref, Slice.from_val] using ctorWrites,
                by simpa only [alloc.vec.Vec.deref, Slice.from_val] using allWrites, rfl⟩⟩
          unfold readIdentity
          apply FieldOutput.bind (byte_output tagAt)
          apply FieldOutput.bind (count_output paramsAt)
          apply FieldOutput.bind (count_output indicesAt)
          apply FieldOutput.bind ctorWire
          apply FieldOutput.bind allWire
          apply FieldOutput.bind (count_output nestedAt)
          apply FieldOutput.bind (flag_output recursiveAt)
          apply FieldOutput.bind (flag_output unsafeFlagAt)
          apply FieldOutput.bind (flag_output isImpAt)
          apply FieldOutput.bind (flag_output isKAt)
          apply FieldOutput.bind (flag_output hasProjAt)
          apply FieldOutput.bind (flag_output hasEtaAt)
          apply FieldOutput.bind (flag_output hasLargeAt)
          exact FieldOutput.pure _
        | Constructor owner params fields unsafeFlag =>
          rw [hDeref] at call
          open_name_write call
          write_payload_step call as tagAt
          write_payload_operand call as ownerRef, ownerRefAt
          write_payload_step call as ownerAt
          write_payload_count call as paramsAt
          write_payload_count call as fieldsAt
          write_payload_step call as unsafeFlagAt
          cases Result.ok_injective call
          refine ⟨.ctor (wireRow ownerRef) params.val fields.val unsafeFlag, ?_, SectionGrowth.decl ownerRefAt,
            by simp only [PayloadIdentityWritten, hDeref]; exact ⟨ownerRef, ownerRefAt, rfl⟩⟩
          unfold readIdentity
          apply FieldOutput.bind (byte_output tagAt)
          apply FieldOutput.bind (row_output ownerAt)
          apply FieldOutput.bind (count_output paramsAt)
          apply FieldOutput.bind (count_output fieldsAt)
          apply FieldOutput.bind (flag_output unsafeFlagAt)
          exact FieldOutput.pure _
    obtain ⟨kind, ⟨kindBytes, kindAt, kindRead⟩, kindGrowth, kindFields⟩ := kindOutput
    obtain ⟨identity, ⟨idBytes, idAt, idRead⟩, identityGrowth, identityFields⟩ := outputAt
    obtain ⟨headBytes, headerAt, headerRead⟩ := header
    refine ⟨⟨row.unsafe_, row.«partial», params.map wireRow, wireRow typeRef, kind, identity⟩,
      headBytes ++ kindBytes ++ idBytes, ?_, headerGrowth.trans (kindGrowth.trans identityGrowth),
      ⟨rfl, rfl, counted, _, _, typed, params, typeRef,
        by simpa only [alloc.vec.Vec.deref, Slice.from_val] using paramWrites, typeRefAt, rfl, rfl,
        input, kindFields, identityFields⟩, ?_⟩
    · rw [idAt, kindAt, headerAt]
      simp only [List.append_assoc]
    · intro suffix
      simp only [List.append_assoc]
      exact read_payload_of_fields (headerRead (kindBytes ++ (idBytes ++ suffix)))
        (kindRead (idBytes ++ suffix)) (idRead suffix)

theorem MemberWrites.payload_at {input earlier index encoder directory payload members final outDir outPayload}
    (writes : MemberWrites input earlier index encoder directory payload members final outDir outPayload)
    {i : Nat} {key : U32} (memberAt : members[i]? = some key) :
    ∃ (row : env.Decl) (before after : Encoder) (writer output : Writer),
      env.Environment.get input.env key = Result.ok (.Ok row) ∧
      parse.artifact.decls.write_decl before writer row = Result.ok (.Ok (), after, output) := by
  induction writes generalizing i with
  | nil => simp at memberAt
  | cons fetched _ _ _ _ _ _ _ payloadAt _ _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at memberAt
      cases memberAt
      exact ⟨_, _, _, _, _, fetched, payloadAt⟩
    | succ i => exact ih memberAt

theorem BlockWrites.payload_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {arg : parse.artifact.Module} {hasher : H}
    {encoder final : Encoder} {directory payload outputDirectory outputPayload : Writer}
    {known : AddressMap} {addresses outputAddresses : alloc.vec.Vec BlockAddress}
    {blocks : List (alloc.vec.Vec U32)}
    (writes : BlockWrites inst input arg hasher encoder directory payload known addresses
      blocks final outputDirectory outputPayload outputAddresses)
    {i j : Nat} {members : alloc.vec.Vec U32} {key : U32}
    (blockAt : blocks[i]? = some members) (memberAt : members.val[j]? = some key) :
    ∃ (row : env.Decl) (before after : Encoder) (writer output : Writer),
      env.Environment.get input.env key = Result.ok (.Ok row) ∧
      parse.artifact.decls.write_decl before writer row = Result.ok (.Ok (), after, output) := by
  induction writes generalizing i with
  | nil => simp at blockAt
  | cons _ wrote _ _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at blockAt
      cases blockAt
      obtain ⟨_, _, _, fields⟩ := write_block_members wrote
      exact fields.payload_at (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using memberAt)
    | succ i => exact ih blockAt

/-- An emitted payload is bound to the committed row and its exact write. -/
def PayloadSourceAt (input : parse.Input) (key : U32) (record : PayloadRec) : Prop :=
  ∃ (row : env.Decl) (encoder final : Encoder) (writer output : Writer) (bytes : WireBytes),
    env.Environment.get input.env key = Result.ok (.Ok row) ∧
    parse.artifact.decls.write_decl encoder writer row = Result.ok (.Ok (), final, output) ∧
    PayloadFieldsWritten encoder final row record ∧ writerBytes output = writerBytes writer ++ bytes ∧
    ∀ suffix, reads readPayload (bytes ++ suffix) record suffix

theorem MemberWrites.payload_decoded {input earlier index encoder directory payload members final outDir outPayload}
    (writes : MemberWrites input earlier index encoder directory payload members final outDir outPayload)
    (canonical : CanonicalQuotPayloads input) :
    ∃ (records : List (PayloadRec × U32)) (emitted : WireBytes),
      records.map Prod.snd = members ∧ writerBytes outPayload = writerBytes payload ++ emitted ∧
      List.Forall₂ (PayloadSourceAt input) members (records.map Prod.fst) ∧
      ∀ suffix, reads (readMany members.length readPayload) (emitted ++ suffix) (records.map Prod.fst) suffix := by
  induction writes with
  | nil => exact ⟨[], [], rfl, by simp, .nil, fun _ => rfl⟩
  | @cons earlier index encoder directory payload nextEncoder nextDirectory nextPayload final outDir outPayload
      member members row display named reference displayEnd parent parentEnd prior nextEarlier
      fetched _ _ _ _ _ _ _ payloadAt _ _ ih =>
    obtain ⟨record, emitted, appended, _, header, parsed⟩ :=
      write_declaration_payload_decoded (fun k s => canonical member row k s fetched) payloadAt
    obtain ⟨records, restBytes, members, restAt, fields, restRead⟩ := ih
    refine ⟨(record, member) :: records, emitted ++ restBytes,
      by simp only [List.map_cons, members], by rw [restAt, appended, List.append_assoc],
      .cons ⟨row, _, _, _, _, emitted, fetched, payloadAt, header, appended, parsed⟩ fields, ?_⟩
    intro suffix
    have first := parsed (restBytes ++ suffix)
    have rest := restRead suffix
    simp only [reads] at first rest
    simp only [reads, List.length_cons, readMany, List.map_cons, List.append_assoc,
      Bind.bind, StateT.bind, Pure.pure, StateT.pure, first, rest, Option.bind_some]

private theorem append_payload_sources {input : parse.Input}
    {left right : List U32} {xs ys : List PayloadRec}
    (first : List.Forall₂ (PayloadSourceAt input) left xs)
    (rest : List.Forall₂ (PayloadSourceAt input) right ys) :
    List.Forall₂ (PayloadSourceAt input) (left ++ right) (xs ++ ys) := by
  induction first with
  | nil => exact rest
  | cons field _ ih => exact .cons field ih

theorem BlockWrites.payload_decoded {H : Type} {inst : parse.artifact.SectionHasher H}
    {input : parse.Input} {arg : parse.artifact.Module} {hasher : H}
    {encoder final : Encoder} {directory payload outputDirectory outputPayload : Writer}
    {known : AddressMap} {addresses outputAddresses : alloc.vec.Vec BlockAddress}
    {blocks : List (alloc.vec.Vec U32)}
    (writes : BlockWrites inst input arg hasher encoder directory payload known addresses
      blocks final outputDirectory outputPayload outputAddresses)
    (canonical : CanonicalQuotPayloads input) :
    ∃ (records : List (PayloadRec × U32)) (emitted : WireBytes),
      records.map Prod.snd = blocks.flatMap (fun b => b.val) ∧
      writerBytes outputPayload = writerBytes payload ++ emitted ∧
      List.Forall₂ (PayloadSourceAt input) (blocks.flatMap (fun b => b.val)) (records.map Prod.fst) ∧
      ∀ suffix, reads (readMany (blocks.flatMap (fun b => b.val)).length readPayload)
        (emitted ++ suffix) (records.map Prod.fst) suffix := by
  induction writes with
  | nil => exact ⟨[], [], rfl, by simp, .nil, fun _ => rfl⟩
  | cons _ wrote _ _ ih =>
    obtain ⟨_, _, _, members⟩ := write_block_members wrote
    obtain ⟨first, emitted, keyOrder, out, fields, read⟩ := members.payload_decoded canonical
    obtain ⟨rest, tailBytes, restRows, restOut, restFields, restRead⟩ := ih
    simp only [alloc.vec.Vec.deref, Slice.from_val] at keyOrder fields read
    refine ⟨first ++ rest, emitted ++ tailBytes, ?_, by rw [restOut, out, List.append_assoc], ?_, ?_⟩
    · simp only [List.map_append, keyOrder, restRows, List.flatMap_cons]
    · simp only [List.flatMap_cons, List.map_append]
      exact append_payload_sources fields restFields
    · intro suffix
      simpa only [List.flatMap_cons, List.length_append, List.map_append, List.append_assoc] using
        readMany_append_of_reads (read (tailBytes ++ suffix)) (restRead suffix)

/-- The section's emitted payload suffix decodes in the order of the writer's
committed declaration keys. -/
theorem WriterBinds.payload_decoded {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product)
    (canonical : CanonicalQuotPayloads call.closed) :
    ∃ (headerBytes payloadBytes : WireBytes) (records : List (PayloadRec × U32)),
      product.bytes.val.map (fun b => UInt8.ofNat b.val) = headerBytes ++ payloadBytes ∧
      records.map Prod.snd = call.rows.declarations.val ∧
      List.Forall₂ (PayloadSourceAt call.closed) call.rows.declarations.val (records.map Prod.fst) ∧
      reads (readMany records.length readPayload) payloadBytes (records.map Prod.fst) ([] : List _) := by
  obtain ⟨rowOrder, _, assembly⟩ := call.section_assembly
  obtain ⟨_, _, encoder, initial, directoryStart, directory, payload, _, _, _, empty, _, writes, _, bytes⟩ := assembly
  obtain ⟨records, emitted, members, appended, fields, read⟩ := writes.payload_decoded canonical
  obtain ⟨manifest, names, levels, terms, _, _, _, _, sectionBytes, _⟩ := bytes.buffers
  have emptyBuffer : writerBytes initial = [] := by
    unfold parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default at empty
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at empty
    rw [← Result.ok_injective empty]
    rfl
  have parsed := read ([] : List _)
  simp only [alloc.vec.Vec.deref, Slice.from_val, List.append_nil] at members parsed
  have recordCount : records.length = (call.blocks.val.flatMap (fun b => b.val)).length := by
    simpa only [List.length_map] using congrArg List.length members
  let pre := manifest.bytes.val ++ (core.num.U32.to_le_bytes names).val ++ encoder.names.bytes.val ++
    (core.num.U32.to_le_bytes levels).val ++ encoder.levels.bytes.val ++ directory.bytes.val ++
    (core.num.U32.to_le_bytes terms).val ++ encoder.terms.bytes.val
  refine ⟨pre.map (fun b => UInt8.ofNat b.val), emitted, records, ?_, members.trans rowOrder.symm,
    ?_, ?_⟩
  · rw [sectionBytes]
    change (pre ++ payload.bytes.val).map _ = _
    rw [List.map_append]
    change _ = _ ++ emitted
    rw [show payload.bytes.val.map (fun b => UInt8.ofNat b.val) = emitted from
      by
        change writerBytes payload = emitted
        simpa only [emptyBuffer, List.nil_append] using appended]
  · simpa only [rowOrder, alloc.vec.Vec.deref, Slice.from_val] using fields
  · rwa [recordCount]

end Layered.Check.ModuleCodec
