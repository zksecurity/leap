import Layered.Check.ModuleTermFields
import Layered.Check.ModuleEncoder

/-! # Independent readings of the writer's name, level and term buffers -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement.ModuleWire Leap.Refinement.Levels

namespace Layered.Check.ModuleCodec

/-- The selected source rows and their decoded records occur in the same order. -/
def TableOutput {α β : Type} (read : Leap.EndStatement.ModuleWire.Field α)
    (related : β → α → Prop) (sources : List β) (before after : Writer) : Prop :=
  ∃ (bytes : WireBytes) (rows : List α),
    writerBytes after = writerBytes before ++ bytes ∧ sources.length ≤ bytes.length ∧
    List.Forall₂ related sources rows ∧
    ∀ tail, reads (readMany sources.length read) (bytes ++ tail) rows tail

theorem TableOutput.empty {α β : Type} (read : Leap.EndStatement.ModuleWire.Field α)
    (related : β → α → Prop) (writer : Writer) : TableOutput read related ([] : List _) writer writer :=
  ⟨[], [], by simp, Nat.zero_le _, .nil, fun _ => rfl⟩

theorem TableOutput.cons {α β : Type} {read : Leap.EndStatement.ModuleWire.Field α}
    {related : β → α → Prop} {source : β} {sources : List β}
    {before middle after : Writer} {row : α} (emptyInput : read ([] : List _) = none)
    (matched : related source row) (head : FieldOutput before middle read row)
    (rest : TableOutput read related sources middle after) :
    TableOutput read related (source :: sources) before after := by
  obtain ⟨first, firstAt, firstRead⟩ := head
  obtain ⟨body, rows, bodyAt, width, bodyMatches, bodyRead⟩ := rest
  have positive : 0 < first.length := by
    cases first with
    | nil =>
      have impossible := firstRead ([] : List _)
      simp only [reads, List.nil_append, emptyInput] at impossible
      cases impossible
    | cons => simp
  refine ⟨first ++ body, row :: rows, by rw [bodyAt, firstAt, List.append_assoc], ?_,
    .cons matched bodyMatches, ?_⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · intro tail
    have readHead := firstRead (body ++ tail)
    have readRest := bodyRead tail
    simp only [reads] at readHead readRest
    simp only [reads, List.length_cons, readMany, Bind.bind, StateT.bind, List.append_assoc,
      readHead, readRest, Option.bind_some, Pure.pure, StateT.pure]

theorem TableOutput.append {α β : Type} {read : Leap.EndStatement.ModuleWire.Field α}
    {related : β → α → Prop} {xs ys : List β} {before middle after : Writer}
    (first : TableOutput read related xs before middle)
    (rest : TableOutput read related ys middle after) :
    TableOutput read related (xs ++ ys) before after := by
  obtain ⟨prefixBytes, values, start, prefixWidth, prefMatched, readPrefix⟩ := first
  obtain ⟨suffix, restValues, finish, suffixWidth, restMatched, readSuffix⟩ := rest
  refine ⟨prefixBytes ++ suffix, values ++ restValues, by rw [finish, start, List.append_assoc], ?_, ?_, ?_⟩
  · simpa only [List.length_append] using Nat.add_le_add prefixWidth suffixWidth
  · clear start prefixWidth readPrefix
    induction prefMatched with
    | nil => exact restMatched
    | cons matched _ ih => exact .cons matched ih
  · intro tail
    simpa only [List.length_append, List.append_assoc] using
      readMany_append_of_reads (readPrefix (suffix ++ tail)) (readSuffix tail)

def NameTextsDecode (env : env.Environment) : Prop :=
  ∀ source parent component, env.name_key source = Result.ok (.Str parent component) →
    ∃ spelling, Leap.EndStatement.strToUTF8? (alloc.sync.Arc.deref component) = some spelling

def NameRecordWritten (encoder : Encoder) : env.NameKey → NameRec → Prop
  | .Root, .root => True
  | .Str parent part, .str ref text => ∃ id,
      nameRowIndex encoder parent = Result.ok id ∧ wireRow (ownRow id) = ref ∧
      Leap.EndStatement.strToUTF8? (alloc.sync.Arc.deref part) = some text
  | .Num parent value, .num ref words => ∃ id,
      nameRowIndex encoder parent = Result.ok id ∧ wireRow (ownRow id) = ref ∧
      words = (num_bigint.biguint.BigUint.digits value.val).map UScalar.val
  | _, _ => False

/-- The source name and the exact operand selected before its row was emitted. -/
def NameSourceAt (input : parse.Input) (source : U32) (row : NameRec) : Prop :=
  ∃ (before : Encoder) (key : env.NameKey),
    before.input = input ∧ before.input.env.name_key source = Result.ok key ∧ NameRecordWritten before key row

private def NameGrowth (before after : Encoder) : Prop :=
  ∃ sources : List U32, after.rows.names.val = before.rows.names.val ++ sources ∧
    TableOutput readName (NameSourceAt before.input) sources before.names after.names

private theorem NameGrowth.of_eq {before after : Encoder}
    (rows : after.rows.names.val = before.rows.names.val) (bytes : after.names = before.names) :
    NameGrowth before after :=
  ⟨[], by simp [rows], bytes.symm ▸ TableOutput.empty _ _ _⟩

private theorem NameGrowth.trans {before middle after : Encoder}
    (first : NameGrowth before middle) (rest : NameGrowth middle after)
    (same : middle.input = before.input) : NameGrowth before after := by
  obtain ⟨xs, start, emitted⟩ := first
  obtain ⟨ys, finish, remaining⟩ := rest
  rw [same] at remaining
  exact ⟨xs ++ ys, by rw [finish, start, List.append_assoc], emitted.append remaining⟩

theorem NameFieldWrites.decoded {encoder : Encoder} {key : env.NameKey} {output : Writer}
    (fields : NameFieldWrites encoder key output)
    (text : ∀ parent component, key = .Str parent component →
      ∃ spelling, Leap.EndStatement.strToUTF8? (alloc.sync.Arc.deref component) = some spelling) :
    ∃ row, NameRecordWritten encoder key row ∧ FieldOutput encoder.names output readName row := by
  cases fields with
  | root tag =>
    refine ⟨.root, trivial, ?_⟩
    unfold readName
    apply FieldOutput.bind (byte_output tag)
    exact FieldOutput.pure _
  | @str parent part id tag ref bytes output tagAt parentAt written partAt blob =>
    obtain ⟨spelling, unicode⟩ := text parent part rfl
    simp only [core.str.Str.as_bytes] at partAt
    cases Result.ok_injective partAt
    refine ⟨.str (wireRow (ownRow id)) spelling, ⟨id, parentAt, rfl, unicode⟩, ?_⟩
    unfold readName
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output written)
    apply FieldOutput.bind (text_output blob unicode)
    exact FieldOutput.pure _
  | @num parent value id tag ref output tagAt parentAt written number =>
    obtain ⟨words, digits, wordOutput⟩ := write_nat_decoded number
    refine ⟨.num (wireRow (ownRow id)) (words.map UScalar.val),
      ⟨id, parentAt, rfl, congrArg (List.map UScalar.val) digits⟩, ?_⟩
    unfold readName
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output written)
    apply FieldOutput.bind wordOutput
    exact FieldOutput.pure _

/-- The suffix of the name table reads back in source-handle order. -/
theorem NameWriteSteps.decoded {before after : Encoder} (writes : NameWriteSteps before after)
    (text : NameTextsDecode before.input.env) : NameGrowth before after := by
  induction writes with
  | nil => exact .of_eq rfl rfl
  | @cons before final source key names id handles previous memo sourceAt field _ appended _ _ ih =>
    obtain ⟨row, matched, decoded⟩ := field.decoded fun _ _ same => text _ _ _ (same ▸ sourceAt)
    obtain ⟨sources, order, rest⟩ := ih text
    refine ⟨source :: sources, ?_, TableOutput.cons rfl ⟨before, key, rfl, sourceAt, matched⟩ decoded rest⟩
    rw [order, appended, List.append_assoc, List.singleton_append]

def LevelRecordWritten (before : Encoder) : Universe → LevelRec → Prop
  | .Zero, .zero => True
  | .Param parameter, .param ref => ∃ row named,
      before.name parameter = Result.ok (.Ok row, named) ∧ wireRow row = ref
  | .Succ child, .succ ref => ∃ id,
      levelRowIndex before child = Result.ok id ∧ wireRow (ownRow id) = ref
  | .Max left right, .max a b | .IMax left right, .imax a b => ∃ l r,
      levelRowIndex before left = Result.ok l ∧ levelRowIndex before right = Result.ok r ∧
      wireRow (ownRow l) = a ∧ wireRow (ownRow r) = b
  | _, _ => False

/-- The emitted universe row carries the flag computed at its actual write. -/
def LevelSourceAt (input : parse.Input) (source : U32 × Bool) (row : LevelRec) : Prop :=
  ∃ (before written : Encoder) (node : Universe),
    before.input = input ∧ levelNode before source.1 = Result.ok node ∧
    LevelFieldWrites before node written ∧ LevelRecordWritten before node row ∧
      levelFlag written node = Result.ok source.2

private def LevelOutput (before after : Encoder) : Prop :=
  ∃ sources : List (U32 × Bool),
    after.rows.levels.val = before.rows.levels.val ++ sources.map Prod.fst ∧
    after.rows.level_parameters.val = before.rows.level_parameters.val ++ sources.map Prod.snd ∧
    TableOutput readLevel (LevelSourceAt before.input) sources before.levels after.levels

private def LevelGrowth (before after : Encoder) : Prop :=
  (LevelArenaWF before.input.t.u.levels → LevelMemoSound before →
    LocalUniversesOK before.input.t.u.levels before.rows →
    LevelMemoSound after ∧ LocalUniversesOK after.input.t.u.levels after.rows) ∧
  LevelOutput before after

private theorem LevelGrowth.of_eq {before after : Encoder}
    (input : after.input = before.input)
    (rows : after.rows.levels.val = before.rows.levels.val)
    (flags : after.rows.level_parameters.val = before.rows.level_parameters.val)
    (memo : after.level_ids = before.level_ids)
    (bytes : after.levels = before.levels) : LevelGrowth before after := by
  refine ⟨?_, [], by simp [rows], by simp [flags], bytes.symm ▸ TableOutput.empty _ _ _⟩
  intro _ sound localOK
  exact ⟨by simpa only [LevelMemoSound, rows, flags, memo] using sound,
    by simpa only [LocalUniversesOK, rows, flags, input] using localOK⟩

private theorem LevelGrowth.trans {before middle after : Encoder}
    (first : LevelGrowth before middle) (rest : LevelGrowth middle after)
    (same : middle.input = before.input) : LevelGrowth before after := by
  obtain ⟨firstOK, xs, start, startFlags, emitted⟩ := first
  obtain ⟨restOK, ys, finish, finishFlags, remaining⟩ := rest
  rw [same] at remaining
  refine ⟨?_, xs ++ ys, by rw [finish, start, List.map_append, List.append_assoc],
    by rw [finishFlags, startFlags, List.map_append, List.append_assoc], emitted.append remaining⟩
  intro wf memo localOK
  obtain ⟨memoAt, localAt⟩ := firstOK wf memo localOK
  exact restOK (same.symm ▸ wf) memoAt localAt

theorem LevelFieldWrites.decoded {before after : Encoder} {node : Universe}
    (fields : LevelFieldWrites before node after) :
    ∃ row, LevelRecordWritten before node row ∧ FieldOutput before.levels after.levels readLevel row := by
  cases fields with
  | zero tag =>
    refine ⟨.zero, trivial, ?_⟩
    unfold readLevel
    apply FieldOutput.bind (byte_output tag)
    exact FieldOutput.pure _
  | @param parameter row named tag out call tagAt refAt =>
    obtain ⟨names, _, _⟩ := name_write_steps call
    refine ⟨.param (wireRow row), ⟨row, named, call, rfl⟩, ?_⟩
    rw [← show named.levels = before.levels from names.term_frame.2.2.2.2.2.1]
    unfold readLevel
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output refAt)
    exact FieldOutput.pure _
  | @succ child id tag out tagAt childAt refAt =>
    refine ⟨.succ (wireRow (ownRow id)), ⟨id, childAt, rfl⟩, ?_⟩
    unfold readLevel
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output refAt)
    exact FieldOutput.pure _
  | @max left right idLeft idRight tag middle out tagAt leftAt leftRef rightAt rightRef =>
    refine ⟨.max (wireRow (ownRow idLeft)) (wireRow (ownRow idRight)),
      ⟨idLeft, idRight, leftAt, rightAt, rfl, rfl⟩, ?_⟩
    unfold readLevel
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftRef)
    apply FieldOutput.bind (row_output rightRef)
    exact FieldOutput.pure _
  | @imax left right idLeft idRight tag middle out tagAt leftAt leftRef rightAt rightRef =>
    refine ⟨.imax (wireRow (ownRow idLeft)) (wireRow (ownRow idRight)),
      ⟨idLeft, idRight, leftAt, rightAt, rfl, rfl⟩, ?_⟩
    unfold readLevel
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftRef)
    apply FieldOutput.bind (row_output rightRef)
    exact FieldOutput.pure _

private theorem LevelFieldWrites.level_frame {before after : Encoder} {u : Universe}
    (fields : LevelFieldWrites before u after) :
    after.input = before.input ∧ after.rows.levels = before.rows.levels ∧
      after.rows.level_parameters = before.rows.level_parameters := by
  cases fields with
  | param call _ _ =>
    obtain ⟨names, _, _⟩ := name_write_steps call
    exact ⟨names.term_frame.1, names.level_frame.1, names.level_frame.2.1⟩
  | zero _ | succ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ => exact ⟨rfl, rfl, rfl⟩

private theorem LevelWriteSteps.output {before after : Encoder} (writes : LevelWriteSteps before after) :
    LevelOutput before after := by
  induction writes with
  | nil => exact ⟨[], by simp, by simp, TableOutput.empty _ _ _⟩
  | @cons before written final source node id flag levels parameters previous memo
    _ sourceAt fields _ appended param flags _ _ ih =>
    obtain ⟨row, matched, decoded⟩ := fields.decoded
    obtain ⟨same, levelAt, flagsAt⟩ := fields.level_frame
    obtain ⟨sources, order, flagOrder, rest⟩ := ih
    refine ⟨(source, flag) :: sources, ?_, ?_,
      TableOutput.cons rfl ⟨before, written, node, rfl, sourceAt, fields, matched, param⟩ decoded
        (by simpa only [same] using rest)⟩
    · rw [order, appended, levelAt, List.append_assoc, List.singleton_append, List.map_cons]
    · rw [flagOrder, flags, flagsAt, List.append_assoc, List.singleton_append, List.map_cons]

/-- The level write emits both columns in order and preserves the physical
meaning of each parameter flag. -/
theorem LevelWriteSteps.decoded {before after : Encoder} (writes : LevelWriteSteps before after) :
    LevelGrowth before after :=
  ⟨writes.universe_store, writes.output⟩

private theorem ArgumentWrites.decoded {before after : Encoder} {args : List U32} {refs : List Row}
    (writes : ArgumentWrites before args refs after) :
    ∃ bytes : WireBytes,
      writerBytes after.terms = writerBytes before.terms ++ bytes ∧ bytes.length = 8 * args.length ∧
      ∀ tail, reads (readMany args.length readRow) (bytes ++ tail) (refs.map wireRow) tail := by
  induction writes with
  | nil => exact ⟨[], by simp, rfl, fun _ => rfl⟩
  | @cons before source rest encoded row wrote refs final level reference _ ih =>
    obtain ⟨levels, _, _⟩ := level_write_steps level
    obtain ⟨first, firstAt, firstRead⟩ := row_output reference
    obtain ⟨suffix, appended, width, readRest⟩ := ih
    have firstWidth : first.length = 8 := by
      have eq := congrArg List.length firstAt
      simp [writerBytes, write_row_bytes reference] at eq
      omega
    refine ⟨first ++ suffix, ?_, ?_, ?_⟩
    · rw [appended]
      change writerBytes wrote ++ suffix = _
      rw [firstAt, levels.term_frame.2.1, List.append_assoc]
    · simp only [List.length_append, List.length_cons, firstWidth]
      omega
    · intro tail
      have head := firstRead (suffix ++ tail)
      have rest := readRest tail
      simp only [reads] at head rest
      simp only [reads, readMany, List.length_cons, List.map_cons, Bind.bind, StateT.bind, List.append_assoc,
        head, rest, Option.bind_some, Pure.pure, StateT.pure]

private theorem ArgumentWrites.frame {before after : Encoder} {args : List U32} {refs : List Row}
    (writes : ArgumentWrites before args refs after) :
    after.input = before.input ∧ after.rows.terms = before.rows.terms ∧ after.addresses = before.addresses := by
  induction writes with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons level _ _ ih =>
    obtain ⟨levels, _, _⟩ := level_write_steps level
    have frame := levels.term_frame
    exact ⟨ih.1.trans frame.1, ih.2.1.trans frame.2.2.1, ih.2.2.trans frame.2.2.2⟩

private theorem literal_support_section {before after : Encoder} {names : Slice Str}
    (mode : before.addresses = none)
    (call : before.address_literal_support names = Result.ok (.Ok (), after)) : after = before := by
  unfold parse.artifact.arena.Encoder.address_literal_support at call
  simp only [mode, core.option.Option.is_none] at call
  exact (congrArg Prod.snd (Result.ok_injective call)).symm

/-- The emitted term record retains the exact key fields and the row indices
assigned by the writer at the corresponding operand calls. -/
def TermRecordWritten (before after : Encoder) : Node → TermRec → Prop
  | .Bound index, .bound value => value = index.val
  | .Sort level, .sort operand => ∃ row encoded,
      wireRow row = operand ∧ before.level level = Result.ok (.Ok row, encoded)
  | .Const head levels, .const operand operands => ∃ row encoded tag headEnd countEnd args refs,
      wireRow row = operand ∧ refs.map wireRow = operands ∧
      before.declaration head = Result.ok (.Ok row, encoded) ∧
      encoded.terms.byte 2#u8 = Result.ok tag ∧ tag.row row = Result.ok headEnd ∧
      expr_ast.universe_args.UniverseArgs.as_slice levels = Result.ok args ∧
      headEnd.count (Slice.len args) = Result.ok (.Ok (), countEnd) ∧
      ArgumentWrites { encoded with terms := countEnd } args.val refs after
  | .App left right, .app a b | .Lam left right, .lam a b | .Pi left right, .pi a b =>
      a = wireRow (ownRow left) ∧ b = wireRow (ownRow right)
  | .Let ty value body, .letE t v b =>
      t = wireRow (ownRow ty) ∧ v = wireRow (ownRow value) ∧ b = wireRow (ownRow body)
  | .Proj parent field child, .proj owner i subject => ∃ row encoded,
      wireRow row = owner ∧ i = field.val ∧ subject = wireRow (ownRow child) ∧
      before.declaration parent = Result.ok (.Ok row, encoded)
  | .Nat value, .natLit words =>
      words = (num_bigint.biguint.BigUint.digits value.val).map UScalar.val
  | .Str value, .strLit text => ∃ string,
      alloc.string.String.as_str (alloc.sync.Arc.deref value) = Result.ok string ∧
      Leap.EndStatement.strToUTF8? string = some text
  | .ByteArray value, .byteArrayLit bytes => bytes = value.val.map fun b => UInt8.ofNat b.val
  | _, _ => False

theorem TermFieldWrites.decoded {before after : Encoder} {node : Node}
    (fields : TermFieldWrites before node after) (mode : before.addresses = none)
    (utf8 : ∀ value string, node = .Str value →
      alloc.string.String.as_str (alloc.sync.Arc.deref value) = Result.ok string →
      ∃ s, Leap.EndStatement.strToUTF8? string = some s) :
    ∃ row : TermRec, TermRecordWritten before after node row ∧ FieldOutput before.terms after.terms readTerm row := by
  cases fields with
  | @bound index tag final tagAt indexAt =>
    refine ⟨.bound index.val, rfl, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (word_output indexAt)
    exact FieldOutput.pure _
  | @sort level encoded row tag final levelAt tagAt refAt =>
    obtain ⟨levels, _, _⟩ := level_write_steps levelAt
    refine ⟨.sort (wireRow row), ⟨row, encoded, rfl, levelAt⟩, ?_⟩
    rw [← levels.term_frame.2.1]
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output refAt)
    exact FieldOutput.pure _
  | @const head levels encoded row tag headEnd countStart countEnd args refs final
    source tagAt refAt countSource countAt arguments wrote =>
    have frame := encoder_section_declaration_frame mode source
    have terms : encoded.terms = before.terms := congrArg (·.terms) frame
    have same : countStart = args := by
      change expr_ast.universe_args.UniverseArgs.as_slice levels = Result.ok countStart at countSource
      exact Result.ok_injective (countSource.symm.trans arguments)
    subst countStart
    obtain ⟨bytes, appended, width, readArgs⟩ := wrote.decoded
    have argsOutput : FieldOutput headEnd after.terms (readVec 8 readRow) (refs.map wireRow) :=
      counted_output (field := fun n => readMany n readRow) (emitted := bytes) (by decide) countAt
        (by simp only [Slice.len_val, Slice.length, width, Nat.mul_comm, Nat.le_refl]) appended
        (by simpa only [Slice.len_val] using readArgs)
    refine ⟨.const (wireRow row) (refs.map wireRow),
      ⟨row, encoded, tag, headEnd, countEnd, args, refs, rfl, rfl, source, tagAt, refAt,
        arguments, countAt, wrote⟩, ?_⟩
    rw [← terms]
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output refAt)
    apply FieldOutput.bind argsOutput
    exact FieldOutput.pure _
  | @app left right tag middle final tagAt leftAt rightAt =>
    refine ⟨.app (wireRow (ownRow left)) (wireRow (ownRow right)), ⟨rfl, rfl⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftAt)
    apply FieldOutput.bind (row_output rightAt)
    exact FieldOutput.pure _
  | @lam left right tag middle final tagAt leftAt rightAt =>
    refine ⟨.lam (wireRow (ownRow left)) (wireRow (ownRow right)), ⟨rfl, rfl⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftAt)
    apply FieldOutput.bind (row_output rightAt)
    exact FieldOutput.pure _
  | @pi left right tag middle final tagAt leftAt rightAt =>
    refine ⟨.pi (wireRow (ownRow left)) (wireRow (ownRow right)), ⟨rfl, rfl⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftAt)
    apply FieldOutput.bind (row_output rightAt)
    exact FieldOutput.pure _
  | @letE ty val body tag typeEnd valueEnd final tagAt typeAt valueAt bodyAt =>
    refine ⟨.letE (wireRow (ownRow ty)) (wireRow (ownRow val)) (wireRow (ownRow body)), ⟨rfl, rfl, rfl⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output typeAt)
    apply FieldOutput.bind (row_output valueAt)
    apply FieldOutput.bind (row_output bodyAt)
    exact FieldOutput.pure _
  | @proj parent field child row encoded tag parentEnd fieldEnd final source tagAt parentAt fieldAt childAt =>
    have terms : encoded.terms = before.terms :=
      congrArg (·.terms) (encoder_section_declaration_frame mode source)
    refine ⟨.proj (wireRow row) field.val (wireRow (ownRow child)),
      ⟨row, encoded, rfl, rfl, rfl, source⟩, ?_⟩
    rw [← terms]
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output parentAt)
    apply FieldOutput.bind (word_output fieldAt)
    apply FieldOutput.bind (row_output childAt)
    exact FieldOutput.pure _
  | @nat value supported tag final support tagAt number =>
    obtain ⟨words, wordsAt, wordOutput⟩ := write_nat_decoded number
    cases literal_support_section mode support
    refine ⟨.natLit (words.map UScalar.val), congrArg (List.map UScalar.val) wordsAt, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind wordOutput
    exact FieldOutput.pure _
  | @str value supported tag string bytes final support tagAt textAt bytesAt written =>
    obtain ⟨text, encoding⟩ := utf8 value string rfl textAt
    simp only [core.str.Str.as_bytes] at bytesAt
    cases Result.ok_injective bytesAt
    cases literal_support_section mode support
    refine ⟨.strLit text, ⟨string, textAt, encoding⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (text_output written encoding)
    exact FieldOutput.pure _
  | @byteArray value supported tag bytes final support tagAt bytesAt written =>
    unfold alloc.vec.Vec.as_slice at bytesAt
    cases Result.ok_injective bytesAt
    cases literal_support_section mode support
    refine ⟨.byteArrayLit (value.val.map fun b : U8 => UInt8.ofNat b.val), by rfl, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (bytes_output written)
    exact FieldOutput.pure _

private theorem TermFieldWrites.frame {before after : Encoder} {node : Node}
    (fields : TermFieldWrites before node after) (mode : before.addresses = none) :
    after.input = before.input ∧ after.rows.terms = before.rows.terms ∧ after.addresses = none := by
  cases fields with
  | bound _ _ | app _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ => exact ⟨rfl, rfl, mode⟩
  | sort source _ _ =>
    obtain ⟨levels, _, _⟩ := level_write_steps source
    exact ⟨levels.term_frame.1, levels.term_frame.2.2.1, levels.term_frame.2.2.2.trans mode⟩
  | const source _ _ _ _ _ written =>
    have frame := encoder_section_declaration_frame mode source
    exact ⟨written.frame.1.trans (congrArg (·.input) frame),
      written.frame.2.1.trans (congrArg (·.rows.terms) frame),
      (written.frame.2.2.trans (congrArg (·.addresses) frame)).trans mode⟩
  | proj source _ _ _ _ =>
    have frame := encoder_section_declaration_frame mode source
    exact ⟨congrArg (·.input) frame, congrArg (·.rows.terms) frame, (congrArg (·.addresses) frame).trans mode⟩
  | nat source _ _ =>
    cases literal_support_section mode source
    exact ⟨rfl, rfl, mode⟩
  | str source _ _ _ _ | byteArray source _ _ _ =>
    cases literal_support_section mode source
    exact ⟨rfl, rfl, mode⟩

/-- String bytes of terms in the actual emitter's source arena. -/
def TermTextsDecode (e : Encoder) : Prop :=
  ∀ source value string, termNode e source = Result.ok (.Str value) →
    alloc.string.String.as_str (alloc.sync.Arc.deref value) = Result.ok string →
    ∃ text, Leap.EndStatement.strToUTF8? string = some text

private theorem TermTextsDecode.of_input {before after : Encoder}
    (same : after.input = before.input) (utf8 : TermTextsDecode before) : TermTextsDecode after := by
  intro source value string node read
  apply utf8 source value string _ read
  simpa only [termNode, same] using node

private theorem term_text_at {before : Encoder} {source : U32} {node key : Node}
    (actual : termNode before source = Result.ok node) (keyed : TermKeyFields before node key)
    (utf8 : TermTextsDecode before) :
    ∀ value string, key = .Str value → alloc.string.String.as_str (alloc.sync.Arc.deref value) = Result.ok string →
      ∃ s, Leap.EndStatement.strToUTF8? string = some s := by
  intro value string isString textAt
  subst key
  cases node <;> simp only [TermKeyFields] at keyed
  all_goals first | contradiction | exact utf8 source value string (keyed ▸ actual) textAt

/-- The selected source cell and its memoized term key at the encoder bind
for one independently decoded term record. -/
def TermSourceAt (input : parse.Input) (source : U32) (record : TermRec) : Prop :=
  ∃ (before written : Encoder) (node key : Node),
    before.input = input ∧ termNode before source = Result.ok node ∧
    TermKeyFields before node key ∧ TermRecordWritten before written key record

/-- An emitted suffix keeps its source handles and the corresponding term
records in the same order. -/
def TermTableGrowth (before after : Encoder) : Prop :=
  ∃ (sources : List U32) (records : List TermRec) (bytes : WireBytes),
    after.rows.terms.val = before.rows.terms.val ++ sources ∧
    writerBytes after.terms = writerBytes before.terms ++ bytes ∧ sources.length ≤ bytes.length ∧
    List.Forall₂ (TermSourceAt before.input) sources records ∧
    ∀ tail, reads (readMany sources.length readTerm) (bytes ++ tail) records tail

private theorem TermTableGrowth.of_eq {before after : Encoder}
    (rows : after.rows.terms.val = before.rows.terms.val) (bytes : after.terms = before.terms) :
    TermTableGrowth before after :=
  ⟨[], [], [], by simp [rows], by simp [bytes], Nat.zero_le _, .nil, fun _ => rfl⟩

private theorem TermTableGrowth.trans {before middle after : Encoder}
    (first : TermTableGrowth before middle) (rest : TermTableGrowth middle after)
    (same : middle.input = before.input) : TermTableGrowth before after := by
  obtain ⟨prefixRows, prefixTerms, prefixBytes, rowAt, byteAt, prefWidth, prefFields, readPrefix⟩ := first
  obtain ⟨suffixRows, suffixTerms, suffixBytes, rows, bytes, suffWidth, suffix, readSuffix⟩ := rest
  rw [same] at suffix
  have matched : List.Forall₂ (TermSourceAt before.input) (prefixRows ++ suffixRows)
      (prefixTerms ++ suffixTerms) := by
    clear rowAt prefWidth readPrefix
    induction prefFields with
    | nil => exact suffix
    | cons goes _ ih => exact .cons goes ih
  refine ⟨prefixRows ++ suffixRows, prefixTerms ++ suffixTerms, prefixBytes ++ suffixBytes,
    by rw [rows, rowAt, List.append_assoc], by rw [bytes, byteAt, List.append_assoc], ?_,
    matched, ?_⟩
  · simpa only [List.length_append] using Nat.add_le_add prefWidth suffWidth
  · intro tail
    simpa only [List.length_append, List.append_assoc] using
      readMany_append_of_reads (readPrefix (suffixBytes ++ tail)) (readSuffix tail)

/-- Key reuse leaves the emitted term records alone. A new key adds the
record at the selected index with its actual source cell and key computation. -/
theorem TermKeySteps.decoded {before after : Encoder} (writes : TermKeySteps before after)
    (mode : before.addresses = none) (utf8 : TermTextsDecode before) : TermTableGrowth before after := by
  induction writes with
  | nil => exact .of_eq rfl rfl
  | @cons before written final source node key id previous memo _ actual keyed recorded _ _ ih =>
    cases recorded with
    | reused _ => exact ih mode utf8
    | added _ _ written appended _ =>
      have fields := write_term_fields written
      have frame := fields.frame mode
      obtain ⟨record, emittedAt, emitted⟩ := fields.decoded mode (term_text_at actual keyed utf8)
      obtain ⟨first, firstAt, firstRead⟩ := emitted
      obtain ⟨sources, records, suffixBytes, order, bytes, width, matching, readRest⟩ :=
        ih frame.2.2 (utf8.of_input frame.1)
      have positive : 0 < first.length := by
        cases first with
        | nil =>
          have impossible := firstRead ([] : List _)
          simp only [reads, List.nil_append, show readTerm List.nil = none by rfl] at impossible
          cases impossible
        | cons => simp
      refine ⟨source :: sources, record :: records, first ++ suffixBytes, ?_, ?_, ?_, ?_, ?_⟩
      · rw [order, appended, frame.2.1, List.append_assoc, List.singleton_append]
      · rw [bytes, firstAt, List.append_assoc]
      · simp only [List.length_cons, List.length_append]
        omega
      · exact .cons ⟨before, _, node, key, rfl, actual, keyed, emittedAt⟩
          (by simpa only [frame.1] using matching)
      · intro tail
        have head := firstRead (suffixBytes ++ tail)
        have rest := readRest tail
        simp only [reads] at head rest
        simp only [reads, readMany, List.length_cons, Bind.bind, StateT.bind, List.append_assoc,
          head, rest, Option.bind_some, Pure.pure, StateT.pure]

private theorem LevelFieldWrites.name_growth {before after : Encoder} {node : Universe}
    (fields : LevelFieldWrites before node after) (utf8 : NameTextsDecode before.input.env) :
    NameGrowth before after ∧ after.input = before.input := by
  cases fields with
  | param call _ _ =>
    obtain ⟨names, _, _⟩ := name_write_steps call
    exact ⟨names.decoded utf8, names.term_frame.1⟩
  | zero _ | succ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ =>
    exact ⟨NameGrowth.of_eq rfl rfl, rfl⟩

private theorem LevelWriteSteps.name_growth {before after : Encoder} (writes : LevelWriteSteps before after)
    (utf8 : NameTextsDecode before.input.env) : NameGrowth before after := by
  induction writes with
  | nil => exact NameGrowth.of_eq rfl rfl
  | cons _ _ field _ _ _ _ _ _ ih =>
    obtain ⟨first, input⟩ := field.name_growth utf8
    exact first.trans (ih (by rwa [input])) input

private theorem ArgumentWrites.name_level_growth {before after : Encoder} {args : List U32} {refs : List Row}
    (writes : ArgumentWrites before args refs after) (utf8 : NameTextsDecode before.input.env) :
    NameGrowth before after ∧ LevelGrowth before after := by
  induction writes with
  | nil => exact ⟨NameGrowth.of_eq rfl rfl, LevelGrowth.of_eq rfl rfl rfl rfl rfl⟩
  | cons level _ _ ih =>
    obtain ⟨levels, _, _⟩ := level_write_steps level
    obtain ⟨restNames, restLevels⟩ := ih (by rwa [levels.term_frame.1])
    exact ⟨(levels.name_growth utf8).trans restNames levels.term_frame.1,
      levels.decoded.trans restLevels levels.term_frame.1⟩

private theorem TermFieldWrites.name_level_growth {before after : Encoder} {node : Node}
    (writes : TermFieldWrites before node after) (mode : before.addresses = none)
    (utf8 : NameTextsDecode before.input.env) : NameGrowth before after ∧ LevelGrowth before after := by
  cases writes with
  | bound _ _ | app _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ =>
    exact ⟨NameGrowth.of_eq rfl rfl, LevelGrowth.of_eq rfl rfl rfl rfl rfl⟩
  | sort called _ _ =>
    obtain ⟨levels, _, _⟩ := level_write_steps called
    exact ⟨levels.name_growth utf8, levels.decoded⟩
  | @const head levels encoded row tag headEnd countStart countEnd args refs final
    called _ _ _ _ _ wrote =>
    have frame := encoder_section_declaration_frame mode called
    have same := congrArg (·.input) frame
    obtain ⟨names, levels⟩ := wrote.name_level_growth (by rwa [same])
    exact ⟨(NameGrowth.of_eq (congrArg (·.rows.names.val) frame) (congrArg (·.names) frame)).trans names same,
      (LevelGrowth.of_eq (congrArg (·.input) frame) (congrArg (·.rows.levels.val) frame)
        (congrArg (·.rows.level_parameters.val) frame) (congrArg (·.level_ids) frame) (congrArg (·.levels) frame)).trans levels same⟩
  | proj source _ _ _ _ =>
    have frame := encoder_section_declaration_frame mode source
    exact ⟨NameGrowth.of_eq (congrArg (·.rows.names.val) frame) (congrArg (·.names) frame),
      LevelGrowth.of_eq (congrArg (·.input) frame) (congrArg (·.rows.levels.val) frame)
        (congrArg (·.rows.level_parameters.val) frame) (congrArg (·.level_ids) frame) (congrArg (·.levels) frame)⟩
  | nat source _ _ =>
    cases literal_support_section mode source
    exact ⟨NameGrowth.of_eq rfl rfl, LevelGrowth.of_eq rfl rfl rfl rfl rfl⟩
  | str source _ _ _ _ | byteArray source _ _ _ =>
    cases literal_support_section mode source
    exact ⟨NameGrowth.of_eq rfl rfl, LevelGrowth.of_eq rfl rfl rfl rfl rfl⟩

private theorem TermKeySteps.name_level_growth {before after : Encoder}
    (writes : TermKeySteps before after) (mode : before.addresses = none)
    (utf8 : NameTextsDecode before.input.env) :
    NameGrowth before after ∧ LevelGrowth before after ∧ after.input = before.input ∧ after.addresses = none := by
  induction writes with
  | nil => exact ⟨NameGrowth.of_eq rfl rfl, LevelGrowth.of_eq rfl rfl rfl rfl rfl, rfl, mode⟩
  | cons _ _ _ recorded _ _ ih =>
    cases recorded with
    | reused _ => exact ih mode utf8
    | added _ _ emitted _ _ =>
      have fields := write_term_fields emitted
      have frame := fields.frame mode
      obtain ⟨names, levels⟩ := fields.name_level_growth mode utf8
      obtain ⟨restNames, restLevels, input, address⟩ := ih frame.2.2 (by rwa [frame.1])
      exact ⟨names.trans restNames frame.1, levels.trans restLevels frame.1, input.trans frame.1, address⟩

private theorem NameWriteSteps.imported_frame {before after : Encoder} (writes : NameWriteSteps before after) :
    after.imported = before.imported := by
  induction writes with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ih

private theorem LevelWriteSteps.imported_frame {before after : Encoder} (writes : LevelWriteSteps before after) :
    after.imported = before.imported := by
  induction writes with
  | nil => rfl
  | cons _ _ field _ _ _ _ _ _ ih =>
    cases field with
    | param call _ _ => exact ih.trans (name_write_steps call).1.imported_frame
    | zero _ | succ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ => exact ih

private theorem NameWriteSteps.module_frame {before after : Encoder}
    (steps : NameWriteSteps before after) : after.module = before.module := by
  induction steps with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ih

private theorem LevelWriteSteps.module_frame {before after : Encoder}
    (steps : LevelWriteSteps before after) : after.module = before.module := by
  induction steps with
  | nil => rfl
  | cons _ _ fields _ _ _ _ _ _ ih =>
    cases fields with
    | param encoded _ _ =>
      exact ih.trans (name_write_steps encoded).1.module_frame
    | zero _ | succ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ => exact ih

private theorem ArgumentWrites.module_frame {before after : Encoder} {args : List U32} {refs : List Row}
    (writes : ArgumentWrites before args refs after) : after.module = before.module := by
  induction writes with
  | nil => rfl
  | cons level _ _ ih => exact ih.trans (level_write_steps level).1.module_frame

private theorem ArgumentWrites.imported_frame {before after : Encoder} {args : List U32} {refs : List Row}
    (writes : ArgumentWrites before args refs after) : after.imported = before.imported := by
  induction writes with
  | nil => rfl
  | cons level _ _ ih => exact ih.trans (level_write_steps level).1.imported_frame

/-- Each sparse entry comes from the source input's installed registry in the
encoder module's import closure, or was present at the start of the write. -/
def SparseGrowth (before after : Encoder) : Prop :=
  after.module = before.module ∧
  ∀ entry ∈ after.imported.val, entry ∈ before.imported.val ∨
    ∃ dependency, parse.views.Input.artifact_imports before.input before.module dependency = Result.ok true ∧
      moduleMapGet before.input.views.artifacts dependency = Result.ok (some entry)

private theorem SparseGrowth.of_eq {before after : Encoder} (sameMod : after.module = before.module)
    (same : after.imported = before.imported) :
    SparseGrowth before after :=
  ⟨sameMod, fun _ member => .inl (same ▸ member)⟩

private theorem SparseGrowth.trans {before middle after : Encoder}
    (first : SparseGrowth before middle) (rest : SparseGrowth middle after)
    (same : middle.input = before.input) : SparseGrowth before after := by
  refine ⟨rest.1.trans first.1, fun entry member => ?_⟩
  rcases rest.2 entry member with prior | lookup
  · exact first.2 entry prior
  · exact .inr (by simpa only [same, first.1] using lookup)

private theorem TermFieldWrites.sparse_growth {before after : Encoder} {node : Node}
    (writes : TermFieldWrites before node after) (mode : before.addresses = none) :
    SparseGrowth before after := by
  cases writes with
  | bound _ _ | app _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ => exact .of_eq rfl rfl
  | sort called _ _ =>
    have steps := (level_write_steps called).1
    exact .of_eq steps.module_frame steps.imported_frame
  | const called _ _ _ _ _ wrote =>
    have hsp := encoder_section_sparse_entries mode called
    refine ⟨wrote.module_frame.trans hsp.1, fun entry found => ?_⟩
    rw [wrote.imported_frame] at found
    exact hsp.2 entry found
  | proj called _ _ _ _ =>
    have hsp := encoder_section_sparse_entries mode called
    exact ⟨hsp.1, fun entry member => hsp.2 entry member⟩
  | nat source _ _ | str source _ _ _ _ | byteArray source _ _ _ =>
    cases literal_support_section mode source
    exact .of_eq rfl rfl

private theorem TermKeySteps.sparse_growth {before after : Encoder}
    (writes : TermKeySteps before after) (mode : before.addresses = none) : SparseGrowth before after := by
  induction writes with
  | nil => exact .of_eq rfl rfl
  | cons _ _ _ recording _ _ ih =>
    cases recording with
    | reused _ => exact ih mode
    | added _ _ emitted _ _ =>
      have fields := write_term_fields emitted
      have frame := fields.frame mode
      exact (fields.sparse_growth mode).trans (ih frame.2.2) frame.1

/-- All three syntax buffers extend in row-vector order during section encoding. -/
def EncoderTableGrowth (before after : Encoder) : Prop :=
  after.input = before.input ∧ after.addresses = none ∧
  NameGrowth before after ∧ LevelGrowth before after ∧
  TermTableGrowth before after ∧ SparseGrowth before after

theorem EncoderTableGrowth.refl {encoder : Encoder} (mode : encoder.addresses = none) :
    EncoderTableGrowth encoder encoder :=
  ⟨rfl, mode, NameGrowth.of_eq rfl rfl, LevelGrowth.of_eq rfl rfl rfl rfl rfl, TermTableGrowth.of_eq rfl rfl,
    SparseGrowth.of_eq rfl rfl⟩

theorem EncoderTableGrowth.trans {before middle after : Encoder}
    (first : EncoderTableGrowth before middle) (rest : EncoderTableGrowth middle after) :
    EncoderTableGrowth before after :=
  ⟨rest.1.trans first.1, rest.2.1, first.2.2.1.trans rest.2.2.1 first.1,
    first.2.2.2.1.trans rest.2.2.2.1 first.1, first.2.2.2.2.1.trans rest.2.2.2.2.1 first.1,
    first.2.2.2.2.2.trans rest.2.2.2.2.2 first.1⟩

def EncoderTextsDecode (encoder : Encoder) : Prop :=
  NameTextsDecode encoder.input.env ∧ TermTextsDecode encoder

theorem EncoderTextsDecode.of_growth {before after : Encoder}
    (growth : EncoderTableGrowth before after) (utf8 : EncoderTextsDecode before) :
    EncoderTextsDecode after :=
  ⟨by rw [growth.1]; exact utf8.1, utf8.2.of_input growth.1⟩

theorem name_table_growth {before after : Encoder} {source : U32} {row : Row}
    (mode : before.addresses = none) (utf8 : EncoderTextsDecode before)
    (call : before.name source = Result.ok (.Ok row, after)) : EncoderTableGrowth before after := by
  obtain ⟨steps, _, _⟩ := name_write_steps call
  obtain ⟨input, terms, termRows, _, _, levels, address⟩ := steps.term_frame
  exact ⟨input, address.trans mode, steps.decoded utf8.1,
    LevelGrowth.of_eq input (congrArg alloc.vec.Vec.val steps.level_frame.1)
      (congrArg alloc.vec.Vec.val steps.level_frame.2.1) steps.level_frame.2.2 levels,
    TermTableGrowth.of_eq (congrArg alloc.vec.Vec.val termRows) terms,
    SparseGrowth.of_eq steps.module_frame steps.imported_frame⟩

theorem level_table_growth {before after : Encoder} {source : U32} {row : Row}
    (mode : before.addresses = none) (utf8 : EncoderTextsDecode before)
    (call : before.level source = Result.ok (.Ok row, after)) : EncoderTableGrowth before after := by
  obtain ⟨steps, _, _⟩ := level_write_steps call
  obtain ⟨input, terms, termRows, address⟩ := steps.term_frame
  exact ⟨input, address.trans mode, steps.name_growth utf8.1, steps.decoded,
    TermTableGrowth.of_eq (congrArg alloc.vec.Vec.val termRows) terms,
    SparseGrowth.of_eq steps.module_frame steps.imported_frame⟩

theorem term_table_growth {before after : Encoder} {source : U32} {row : Row}
    (mode : before.addresses = none) (utf8 : EncoderTextsDecode before)
    (call : before.term source = Result.ok (.Ok row, after)) : EncoderTableGrowth before after := by
  obtain ⟨steps, _, _⟩ := term_write_steps call
  obtain ⟨names, levels, input, address⟩ := steps.name_level_growth mode utf8.1
  exact ⟨input, address, names, levels, steps.decoded mode utf8.2, steps.sparse_growth mode⟩

theorem declaration_table_growth {before after : Encoder} {source : U32} {row : Row}
    (mode : before.addresses = none)
    (call : before.declaration source = Result.ok (.Ok row, after)) : EncoderTableGrowth before after := by
  have frame := encoder_section_declaration_frame mode call
  exact ⟨congrArg (·.input) frame, (congrArg (·.addresses) frame).trans mode,
    NameGrowth.of_eq (congrArg (·.rows.names.val) frame) (congrArg (·.names) frame),
    LevelGrowth.of_eq (congrArg (·.input) frame) (congrArg (·.rows.levels.val) frame)
        (congrArg (·.rows.level_parameters.val) frame) (congrArg (·.level_ids) frame) (congrArg (·.levels) frame),
    TermTableGrowth.of_eq (congrArg (·.rows.terms.val) frame) (congrArg (·.terms) frame),
    encoder_section_sparse_entries mode call⟩

end Layered.Check.ModuleCodec
