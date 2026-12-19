import Layered.Check.ModuleReader

/-! # Recursor rule payloads -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev Reader := parse.artifact.wire.Reader
private abbrev BlockReader := parse.artifact.decls.BlockReader
private abbrev Writer := parse.artifact.wire.Writer
private abbrev Encoder := parse.artifact.arena.Encoder
private abbrev Rules := alloc.vec.Vec env.Rule

/-- Each reference in a decoded rule uses the block and the input supplied to
the reader's own rule loop. -/
def RuleReadAt (block : BlockReader) (input : parse.Input) (wire : RuleRec) (rule : env.Rule) : Prop :=
  ∃ ctor rhs : parse.artifact.wire.Row,
    wire.ctor = wireRow ctor ∧ wire.rhs = wireRow rhs ∧ wire.fields = rule.nfields.val ∧
    block.decl ctor true = Result.ok (.Ok rule.ctor) ∧ block.term input rhs true = Result.ok (.Ok rule.rhs)

private abbrev RuleReadReturn :=
  (core.result.Result env.Decl (error_ast.Error error.Diagnostic) × Reader) ⊕
    (Reader × Usize × Usize × Usize × Usize × Rules × Bool × U32)

private def ruleReadResult (block : BlockReader) (input : parse.Input)
    (reader : Reader) (prior : Rules) (start count : Nat)
    (params indices motives minors : Usize) (k : Bool) (induct : U32) : RuleReadReturn → Prop
  | .inl (.Err _, _) => True
  | .inl (.Ok _, _) => False
  | .inr (tail, np, ni, nm, nn, rules, hasK, owner) =>
    np = params ∧ ni = indices ∧ nm = motives ∧ nn = minors ∧ hasK = k ∧ owner = induct ∧
    ∃ records : List (RuleRec × env.Rule),
      records.length = count - start ∧
      reads (readMany records.length readRule) (remainingBytes reader) (records.map Prod.fst) (remainingBytes tail) ∧
      (∀ r ∈ records, RuleReadAt block input r.1 r.2) ∧ rules.val = prior.val ++ records.map Prod.snd

local macro "open_rule_bind " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

-- The extracted rule reader represents early errors with nested sums.
private theorem read_rule_loop (block : BlockReader) :
    ∀ number input reader group index unsafeFlag partialFlag params tyRef tag ty np ni nm nn k
      induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 returned,
      block.declaration_loop number input reader group index unsafeFlag partialFlag params tyRef tag
        ty np ni nm nn k induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 = Result.ok returned →
      ruleReadResult { block with block := number } input reader rules j.val count.val np ni nm nn k induct returned := by
  partial_induct parse.artifact.decls.BlockReader.declaration_loop
  intro loop ih number input reader group index unsafeFlag partialFlag params tyRef tag ty np ni nm nn k
    induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 returned call
  dsimp! only at call
  split at call
  · rename_i more
    obtain ⟨⟨ref, first⟩, ctorAt, call⟩ := bind_eq_ok call
    cases ref with
    | Err _ =>
      open_rule_bind call
      cases Result.ok_injective call
      trivial
    | Ok ctorRef =>
      open_rule_bind call
      obtain ⟨decl, boundCtor, call⟩ := bind_eq_ok call
      cases decl with
      | Err _ =>
        open_rule_bind call
        cases Result.ok_injective call
        trivial
      | Ok ctor =>
        open_rule_bind call
        obtain ⟨⟨arity, middle⟩, arityAt, call⟩ := bind_eq_ok call
        cases arity with
        | Err _ =>
          open_rule_bind call
          cases Result.ok_injective call
          trivial
        | Ok arity =>
          open_rule_bind call
          obtain ⟨⟨ref, last⟩, rhsAt, call⟩ := bind_eq_ok call
          cases ref with
          | Err _ =>
            open_rule_bind call
            cases Result.ok_injective call
            trivial
          | Ok rhsRef =>
            open_rule_bind call
            obtain ⟨term, boundRhs, call⟩ := bind_eq_ok call
            cases term with
            | Err _ =>
              open_rule_bind call
              cases Result.ok_injective call
              trivial
            | Ok rhs =>
              open_rule_bind call
              obtain ⟨added, addedAt, call⟩ := bind_eq_ok call
              have following := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ returned call
              rcases returned with stopped | ⟨tail, np', ni', nm', nn', installed, k', owner⟩
              · rcases stopped with ⟨status, _⟩
                cases status <;> exact following
              · obtain ⟨npEq, niEq, nmEq, nnEq, kEq, ownerEq, records, len, read, bound, appended⟩ := following
                let rule : env.Rule := ⟨ctor, UScalar.cast .Usize arity, rhs⟩
                let wire : RuleRec := ⟨wireRow ctorRef, arity.val, wireRow rhsRef⟩
                have fields : rule.nfields.val = arity.val := by dsimp [rule]; scalar_tac
                have more : j.val < count.val := more
                have next := usize_wrapping_succ_val j more (by scalar_tac)
                refine ⟨npEq, niEq, nmEq, nnEq, kEq, ownerEq, (wire, rule) :: records, ?_, ?_, ?_, ?_⟩
                · simp only [List.length_cons] at *
                  omega
                · have ctorWire := readRow_of_raw (reader_row_fields ctorAt)
                  have fieldsWire := reader_u32_fields arityAt
                  have rhsWire := readRow_of_raw (reader_row_fields rhsAt)
                  simp only [reads] at ctorWire fieldsWire rhsWire
                  simp only [reads, readRule, Bind.bind, Pure.pure] at read
                  simp [reads, readMany, readRule, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                    ctorWire, fieldsWire, rhsWire, read, wire]
                · intro recorded present
                  rcases List.mem_cons.mp present with rfl | earlier
                  · exact ⟨ctorRef, rhsRef, rfl, rfl, fields.symm, boundCtor, boundRhs⟩
                  · exact bound recorded earlier
                · rw [appended, vec_push_val addedAt, List.map_cons, List.append_assoc, List.singleton_append]
  · rename_i done
    cases Result.ok_injective call
    have le : count.val ≤ j.val := Nat.le_of_not_gt done
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, [], (Nat.sub_eq_zero_of_le le).symm, rfl, by simp, by simp⟩

/-- A successful recursor rule loop parses exactly its counted suffix and pushes the
decoded rules in the same order. -/
theorem read_rule_payloads {block : BlockReader} {number : U32} {input : parse.Input} {reader tail : Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {unsafeFlag partialFlag : Bool}
    {params : alloc.vec.Vec U32} {tyRef : parse.artifact.wire.Row} {tag : U8} {ty : U32}
    {np ni nm nn np' ni' nm' nn' count j : Usize} {k k' : Bool} {induct induct' : U32} {rules installed : Rules}
    {s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Slice U8}
    (call : block.declaration_loop number input reader group index unsafeFlag partialFlag params tyRef tag
      ty np ni nm nn k induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 =
      Result.ok (.inr (tail, np', ni', nm', nn', installed, k', induct'))) :
    ∃ records : List (RuleRec × env.Rule),
      records.length = count.val - j.val ∧
      reads (readMany records.length readRule) (remainingBytes reader) (records.map Prod.fst) (remainingBytes tail) ∧
      (∀ r ∈ records, RuleReadAt { block with block := number } input r.1 r.2) ∧
      installed.val = rules.val ++ records.map Prod.snd := by
  have observed := read_rule_loop block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
  exact observed.2.2.2.2.2.2

/-- Full form of `read_rule_payloads`, retaining the loop's preserved recursor header fields. -/
theorem read_rule_payloads_header {block : BlockReader} {number : U32} {input : parse.Input} {reader tail : Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {unsafeFlag partialFlag : Bool}
    {params : alloc.vec.Vec U32} {tyRef : parse.artifact.wire.Row} {tag : U8} {ty : U32}
    {np ni nm nn np' ni' nm' nn' count j : Usize} {k k' : Bool} {induct induct' : U32} {rules installed : Rules}
    {s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Slice U8}
    (call : block.declaration_loop number input reader group index unsafeFlag partialFlag params tyRef tag
      ty np ni nm nn k induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 =
      Result.ok (.inr (tail, np', ni', nm', nn', installed, k', induct'))) :
    np' = np ∧ ni' = ni ∧ nm' = nm ∧ nn' = nn ∧ k' = k ∧ induct' = induct ∧
    ∃ records : List (RuleRec × env.Rule),
      records.length = count.val - j.val ∧
      reads (readMany records.length readRule) (remainingBytes reader) (records.map Prod.fst) (remainingBytes tail) ∧
      (∀ r ∈ records, RuleReadAt { block with block := number } input r.1 r.2) ∧
      installed.val = rules.val ++ records.map Prod.snd :=
  read_rule_loop block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call

/-- The writer takes the constructor, field count and RHS from the same
stored rule and appends the three encoded operands in order. -/
inductive RuleWrites : Encoder → Writer → List env.Rule → Encoder → Writer → Prop
  | nil {encoder writer} : RuleWrites encoder writer ([] : List _) encoder writer
  | cons {encoder writer afterCtor ctorEnd fieldEnd nextEncoder nextWriter final output
      rule rules ctorRef rhsRef}
      (ctor : encoder.declaration rule.ctor = Result.ok (.Ok ctorRef, afterCtor))
      (ctorAt : writer.row ctorRef = Result.ok ctorEnd)
      (fieldsAt : ctorEnd.count rule.nfields = Result.ok (.Ok (), fieldEnd))
      (rhs : afterCtor.term rule.rhs = Result.ok (.Ok rhsRef, nextEncoder))
      (rhsAt : fieldEnd.row rhsRef = Result.ok nextWriter)
      (rest : RuleWrites nextEncoder nextWriter rules final output) :
      RuleWrites encoder writer (rule :: rules) final output

private abbrev RuleWriteReturn :=
  (core.result.Result Unit (error_ast.Error error.Diagnostic) × Encoder × Writer) ⊕ (Encoder × Writer)

private def ruleWriteResult (encoder : Encoder) (writer : Writer) (rules : List env.Rule) : RuleWriteReturn → Prop
  | .inl (.Err _, _, _) => True
  | .inl (.Ok _, _, _) => False
  | .inr (final, output) => RuleWrites encoder writer rules final output

private theorem write_rule_loop :
    ∀ encoder writer declName params ty np ni nm nn rules k induct unsafeFlag partialFlag id j stage1 stage2 returned,
      parse.artifact.decls.write_decl_loop encoder writer declName params ty np ni nm nn rules k induct
        unsafeFlag partialFlag id j stage1 stage2 = Result.ok returned →
      ruleWriteResult encoder writer (rules.val.drop j.val) returned := by
  partial_induct parse.artifact.decls.write_decl_loop
  intro loop ih encoder writer declName params ty np ni nm nn rules k induct unsafeFlag partialFlag id j stage1 stage2
    returned call
  dsimp only at call
  split at call
  · rename_i more
    obtain ⟨rule, selected, call⟩ := bind_eq_ok call
    obtain ⟨⟨ctor, named⟩, ctorAt, call⟩ := bind_eq_ok call
    cases ctor with
    | Err _ =>
      open_rule_bind call
      cases Result.ok_injective call
      trivial
    | Ok ctor =>
      open_rule_bind call
      obtain ⟨ctorEnd, ctorWritten, call⟩ := bind_eq_ok call
      obtain ⟨⟨count, fieldEnd⟩, fieldsWritten, call⟩ := bind_eq_ok call
      cases count with
      | Err _ =>
        open_rule_bind call
        cases Result.ok_injective call
        trivial
      | Ok good =>
        cases good
        open_rule_bind call
        obtain ⟨⟨rhs, next⟩, rhsAt, call⟩ := bind_eq_ok call
        cases rhs with
        | Err _ =>
          open_rule_bind call
          cases Result.ok_injective call
          trivial
        | Ok rhs =>
          open_rule_bind call
          obtain ⟨nextWriter, rhsWritten, call⟩ := bind_eq_ok call
          have later := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ returned call
          rcases returned with stopped | ⟨final, output⟩
          · rcases stopped with ⟨status, _, _⟩
            cases status <;> exact later
          · change j.val < (alloc.vec.Vec.len rules).val at more
            have within : j.val < rules.val.length := by simpa only [alloc.vec.Vec.len_val] using more
            have next := usize_wrapping_succ_val j within (by scalar_tac)
            have picked : rules.val[j.val]? = some rule := by
              simp only [alloc.vec.Vec.index, Slice.index_usize, Slice.getElem?_Usize_eq] at selected
              cases hit : rules.slice.val[j.val]? with
              | none => simp [hit] at selected
              | some row =>
                have equal : row = rule := by simpa [hit] using selected
                simpa only [alloc.vec.Vec.val, equal] using hit
            have head := List.drop_eq_getElem_cons (l := rules.val) within
            rw [List.getElem?_eq_getElem within] at picked
            have chosen := Option.some.inj picked
            unfold ruleWriteResult at later ⊢
            rw [next] at later
            rw [head, chosen]
            exact .cons ctorAt ctorWritten fieldsWritten rhsAt rhsWritten later
  · rename_i done
    cases Result.ok_injective call
    change ¬ j.val < (alloc.vec.Vec.len rules).val at done
    rw [alloc.vec.Vec.len_val] at done
    have past : rules.val.length ≤ j.val := Nat.le_of_not_gt done
    unfold ruleWriteResult
    rw [List.drop_eq_nil_of_le past]
    exact .nil

theorem write_rule_payloads {encoder final : Encoder} {writer output : Writer}
    {declName ty induct : U32} {params : alloc.vec.Vec U32} {np ni nm nn j : Usize} {rules : Rules}
    {k unsafeFlag partialFlag : Bool} {id : Option (alloc.sync.Arc env.Identity)} {stage1 stage2 : parse.Input}
    (call : parse.artifact.decls.write_decl_loop encoder writer declName params ty np ni nm nn
      rules k induct unsafeFlag partialFlag id j stage1 stage2 = Result.ok (.inr (final, output))) :
    RuleWrites encoder writer (rules.val.drop j.val) final output :=
  write_rule_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call

theorem write_rule_loop_no_early_success {encoder output : Encoder} {writer tail : Writer}
    {declName ty induct : U32} {params : alloc.vec.Vec U32} {np ni nm nn j : Usize} {rules : Rules}
    {k unsafeFlag partialFlag : Bool} {id : Option (alloc.sync.Arc env.Identity)} {stage1 stage2 : parse.Input}
    (call : parse.artifact.decls.write_decl_loop encoder writer declName params ty np ni nm nn
      rules k induct unsafeFlag partialFlag id j stage1 stage2 = Result.ok (.inl (.Ok (), output, tail))) :
    False :=
  write_rule_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call

/-- Each wire rule records the constructor and RHS references returned by
the successive encoder calls on the corresponding physical rule. -/
inductive RuleOperandsWritten : Encoder → List env.Rule → List RuleRec → Encoder → Prop
  | nil {encoder} : RuleOperandsWritten encoder ([] : List _) [] encoder
  | cons {encoder afterCtor afterRhs final rule rules ctorRef rhsRef records}
      (ctor : encoder.declaration rule.ctor = Result.ok (.Ok ctorRef, afterCtor))
      (rhs : afterCtor.term rule.rhs = Result.ok (.Ok rhsRef, afterRhs))
      (rest : RuleOperandsWritten afterRhs rules records final) :
      RuleOperandsWritten encoder (rule :: rules)
        (⟨wireRow ctorRef, rule.nfields.val, wireRow rhsRef⟩ :: records) final

/-- The suffix emitted by the rule writer is accepted by the independent parser
in storage order and leaves the following bytes untouched. -/
theorem RuleWrites.decoded {encoder writer rules final output}
    (trace : RuleWrites encoder writer rules final output) :
    ∃ (records : List RuleRec) (emitted : WireBytes),
      writerBytes output = writerBytes writer ++ emitted ∧ emitted.length = 20 * rules.length ∧
      RuleOperandsWritten encoder rules records final ∧
      ∀ suffix, reads (readMany rules.length readRule) (emitted ++ suffix) records suffix := by
  induction trace with
  | nil => exact ⟨[], [], by simp, rfl, .nil, fun _ => rfl⟩
  | @cons encoder writer afterCtor ctorEnd fieldEnd nextEncoder nextWriter final output
      rule rules ctorRef rhsRef ctorCall ctorAt fieldsAt rhsCall rhsAt _ ih =>
    obtain ⟨records, suffixBytes, written, restSize, operands, parseRest⟩ := ih
    obtain ⟨fieldWord, narrowed, fieldAt⟩ := written_count_word fieldsAt
    let ctorBytes := (writerBytes ctorEnd).drop (writerBytes writer).length
    let fieldBytes := (writerBytes fieldEnd).drop (writerBytes ctorEnd).length
    let rhsBytes := (writerBytes nextWriter).drop (writerBytes fieldEnd).length
    have ctorPrefix : writerBytes ctorEnd = writerBytes writer ++ ctorBytes := by
      simp only [ctorBytes, writerBytes, write_row_bytes ctorAt, List.map_append, List.drop_left]
    have fieldPrefix : writerBytes fieldEnd = writerBytes ctorEnd ++ fieldBytes := by
      simp only [fieldBytes, writerBytes, write_u32_bytes fieldAt, List.map_append, List.drop_left]
    have rhsPrefix : writerBytes nextWriter = writerBytes fieldEnd ++ rhsBytes := by
      simp only [rhsBytes, writerBytes, write_row_bytes rhsAt, List.map_append, List.drop_left]
    refine ⟨⟨wireRow ctorRef, rule.nfields.val, wireRow rhsRef⟩ :: records,
      ctorBytes ++ (fieldBytes ++ (rhsBytes ++ suffixBytes)), ?_, ?_, .cons ctorCall rhsCall operands, ?_⟩
    · simp only [written, rhsPrefix, fieldPrefix, ctorPrefix, List.append_assoc]
    · have ctorSize : ctorBytes.length = 8 := by simp [ctorBytes, writerBytes, write_row_bytes ctorAt]
      have fieldsSize : fieldBytes.length = 4 := by simp [fieldBytes, writerBytes, write_u32_bytes fieldAt]
      have rhsSize : rhsBytes.length = 8 := by simp [rhsBytes, writerBytes, write_row_bytes rhsAt]
      simp only [List.length_append, List.length_cons, ctorSize, fieldsSize, rhsSize, restSize]
      omega
    · intro suffix
      have ctor := readRow_of_raw (writer_row_fields ctorAt (fieldBytes ++ (rhsBytes ++ (suffixBytes ++ suffix))))
      have fields := writer_u32_fields fieldAt (rhsBytes ++ (suffixBytes ++ suffix))
      have rhs := readRow_of_raw (writer_row_fields rhsAt (suffixBytes ++ suffix))
      have readRest := parseRest suffix
      rw [index32_value narrowed] at fields
      simp only [reads] at ctor fields rhs
      simp only [reads, readRule, Bind.bind, Pure.pure] at readRest
      simp [reads, readMany, readRule, Bind.bind, StateT.bind, Pure.pure, StateT.pure, List.append_assoc,
        ctorBytes, fieldBytes, rhsBytes, ctor, fields, rhs, readRest]

end Layered.Check.ModuleCodec
