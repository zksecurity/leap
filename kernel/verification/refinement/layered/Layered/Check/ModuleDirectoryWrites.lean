import Layered.Check.ModuleWriterAssembly
import Layered.Check.ModuleDirectory
import Layered.Check.ModuleManifest

/-! # Declaration members emitted by the section writer -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev EarlierMembers :=
  std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global

private noncomputable abbrev lookupEarlier (earlier : EarlierMembers) (key : U32) :=
  std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 earlier key

private noncomputable abbrev rememberEarlier (earlier : EarlierMembers) (key : U32) (index : Usize) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher earlier key index

def MemberParent (input : parse.Input) (earlier : EarlierMembers) (member : U32)
    (kind : env.Kind) (parent : Option Usize) : Prop :=
  match kind with
  | .Recursor .. =>
    ∃ key suffix index, env.Environment.name_key input.env member = Result.ok (.Str key suffix) ∧
      lookupEarlier earlier key = Result.ok (some index) ∧ parent = some index
  | _ => parent = none

private abbrev BlockResult :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder ×
    parse.artifact.wire.Writer × parse.artifact.wire.Writer

private abbrev BlockLoopResult := BlockResult ⊕
  (parse.artifact.arena.Encoder × parse.artifact.wire.Writer × parse.artifact.wire.Writer)

inductive ParentWrite : Option Usize → parse.artifact.wire.Writer → parse.artifact.wire.Writer → Prop
  | none {before after} (flag : before.flag false = Result.ok after) : ParentWrite none before after
  | some {before flagEnd after index word}
      (flag : before.flag true = Result.ok flagEnd)
      (narrowed : parse.artifact.wire.index32 index = Result.ok (.Ok word))
      (written : flagEnd.u32 word = Result.ok after) : ParentWrite (some index) before after

/-- The directory and payload loops use the same fetched declaration for
display, parameter count and serialized fields. -/
inductive MemberWrites (input : parse.Input) : EarlierMembers → Usize →
    parse.artifact.arena.Encoder → parse.artifact.wire.Writer → parse.artifact.wire.Writer →
    List U32 → parse.artifact.arena.Encoder → parse.artifact.wire.Writer → parse.artifact.wire.Writer → Prop
  | nil {earlier index encoder directory payload} :
      MemberWrites input earlier index encoder directory payload ([] : List _) encoder directory payload
  | cons {earlier index encoder directory payload nextEncoder nextDirectory nextPayload final outDir outPayload
      member members row display named reference displayEnd parent parentEnd prior nextEarlier}
      (fetched : env.Environment.get input.env member = Result.ok (.Ok row))
      (spelling : parse.views.Input.committed_display_name input member = Result.ok display)
      (relocatable : parse.artifact.decls.check_relocation input display member = Result.ok (.Ok ()))
      (namedAt : encoder.name display = Result.ok (.Ok reference, named))
      (displayAt : directory.row reference = Result.ok displayEnd)
      (parentOf : MemberParent input earlier member row.kind parent)
      (parentAt : ParentWrite parent displayEnd parentEnd)
      (arityAt : parentEnd.count (alloc.vec.Vec.len row.params) = Result.ok (.Ok (), nextDirectory))
      (payloadAt : parse.artifact.decls.write_decl named payload row = Result.ok (.Ok (), nextEncoder, nextPayload))
      (registered : rememberEarlier earlier member index = Result.ok (prior, nextEarlier))
      (rest : MemberWrites input nextEarlier (index.wrapping_add 1#usize) nextEncoder nextDirectory nextPayload
        members final outDir outPayload) :
      MemberWrites input earlier index encoder directory payload (member :: members) final outDir outPayload

private def memberWritesResult (input : parse.Input) (earlier : EarlierMembers) (index : Usize)
    (encoder : parse.artifact.arena.Encoder)
    (directory payload : parse.artifact.wire.Writer) (members : List U32) : BlockLoopResult → Prop
  | .inl (.Ok (), _, _, _) => False
  | .inl (.Err _, _, _, _) => True
  | .inr (final, outDir, outPayload) =>
    MemberWrites input earlier index encoder directory payload members final outDir outPayload

open Lean.Parser.Tactic in
local macro "unpack_member " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

private theorem member_parent_written {parent : Option Usize}
    {before flagEnd payload : parse.artifact.wire.Writer} {encoder : parse.artifact.arena.Encoder}
    {result : parse.artifact.wire.Writer ⊕ BlockResult}
    (parentAt : (match parent with
      | none => Result.ok (.inl flagEnd)
      | some index => do
        let narrowed ← parse.artifact.wire.index32 index
        match narrowed with
        | .Ok word =>
          let written ← flagEnd.u32 word
          Result.ok (.inl written)
        | .Err err => Result.ok (.inr (.Err err, encoder, flagEnd, payload))) = Result.ok result)
    (flagAt : before.flag (core.option.Option.is_some parent) = Result.ok flagEnd) :
    match result with
    | .inl done => ParentWrite parent before done
    | .inr (.Ok (), _, _, _) => False
    | .inr (.Err _, _, _, _) => True := by
  cases parent with
  | none =>
    cases Result.ok_injective parentAt
    exact .none flagAt
  | some index =>
    dsimp! only at parentAt
    obtain ⟨value, narrowed, parentAt⟩ := bind_eq_ok parentAt
    cases value with
    | Err err => cases Result.ok_injective parentAt; trivial
    | Ok word =>
      obtain ⟨_, written, parentAt⟩ := bind_eq_ok parentAt
      cases Result.ok_injective parentAt
      exact .some flagAt narrowed written

private theorem member_writes_cons {names : Slice U32} {input : parse.Input}
    {earlier nextEarlier : EarlierMembers} {index : Usize} {member : U32}
    {encoder nextEncoder : parse.artifact.arena.Encoder}
    {directory payload nextDirectory nextPayload : parse.artifact.wire.Writer} {result : BlockLoopResult}
    (selected : names.index_usize index = Result.ok member)
    (rest : memberWritesResult input nextEarlier (index.wrapping_add 1#usize) nextEncoder nextDirectory
      nextPayload (names.val.drop (index.wrapping_add 1#usize).val) result)
    (prepend : ∀ final outDir outPayload,
      MemberWrites input nextEarlier (index.wrapping_add 1#usize) nextEncoder nextDirectory nextPayload
        (names.val.drop (index.wrapping_add 1#usize).val) final outDir outPayload →
      MemberWrites input earlier index encoder directory payload
        (member :: names.val.drop (index.wrapping_add 1#usize).val) final outDir outPayload) :
    memberWritesResult input earlier index encoder directory payload (names.val.drop index.val) result := by
  obtain ⟨within, memberAt⟩ := slice_index_val selected
  have advanced : (index.wrapping_add 1#usize).val = index.val + 1 :=
    usize_wrapping_succ_val index within (by scalar_tac)
  cases result with
  | inl stopped =>
    rcases stopped with ⟨status, rejectedEncoder, rejectedDirectory, rejectedPayload⟩
    cases status <;> exact rest
  | inr completed =>
    rcases completed with ⟨final, outDir, outPayload⟩
    change MemberWrites input earlier index encoder directory payload (names.val.drop index.val) final outDir outPayload
    rw [List.drop_eq_getElem_cons within, ← memberAt, ← advanced]
    exact prepend final outDir outPayload rest

-- Invert the nested result and sum cases of the extracted member loop.
private theorem write_block_loop_members (names : Slice U32) :
    ∀ input encoder directory payload row group earlier index first saved result,
      parse.artifact.decls.write_block_loop names input encoder directory payload row group
        earlier index first saved = Result.ok result →
      memberWritesResult input earlier index encoder directory payload (names.val.drop index.val) result := by
  partial_induct parse.artifact.decls.write_block_loop
  intro rec ih input encoder directory payload row group earlier index first saved result call
  dsimp only at call
  split at call
  · obtain ⟨member, selected, call⟩ := bind_eq_ok call
    obtain ⟨found, fetched, call⟩ := bind_eq_ok call
    cases found with
    | Err err =>
      simp only [bind_ok] at call
      cases Result.ok_injective call
      trivial
    | Ok value =>
      unpack_member call
      obtain ⟨display, spelling, call⟩ := bind_eq_ok call
      obtain ⟨valid, relocated, call⟩ := bind_eq_ok call
      cases valid with
      | Err err =>
        simp only [bind_ok] at call
        cases Result.ok_injective call
        trivial
      | Ok accepted =>
        cases accepted
        unpack_member call
        obtain ⟨⟨named, nextEncoder⟩, namedAt, call⟩ := bind_eq_ok call
        cases named with
        | Err err =>
          simp only [bind_ok] at call
          cases Result.ok_injective call
          trivial
        | Ok reference =>
          unpack_member call
          obtain ⟨displayEnd, displayAt, call⟩ := bind_eq_ok call
          obtain ⟨⟨kind, needsParent⟩, chosenKind, call⟩ := bind_eq_ok call
          have sameKind : kind = value.kind := by
            cases h : value.kind <;> simp only [h] at chosenKind <;>
              exact (congrArg Prod.fst (Result.ok_injective chosenKind)).symm
          subst kind
          unpack_member call
          obtain ⟨link, linkAt, call⟩ := bind_eq_ok call
          cases link with
          | inr stopped =>
            rcases stopped with ⟨status, _, _, _⟩
            unpack_member call
            cases Result.ok_injective call
            cases status with
            | Err err => trivial
            | Ok done =>
              cases done
              change False
              split at linkAt
              · obtain ⟨key, _, linkAt⟩ := bind_eq_ok linkAt
                cases key
                all_goals unpack_member linkAt
                all_goals try
                  obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                  cases Result.ok_injective linkAt
                case Str =>
                  obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                  obtain ⟨selected, _, linkAt⟩ := bind_eq_ok linkAt
                  cases selected with
                  | Err err =>
                    unpack_member linkAt
                    obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                    cases Result.ok_injective linkAt
                  | Ok _ => cases Result.ok_injective linkAt
              · cases Result.ok_injective linkAt
          | inl parent =>
            have parentOf : MemberParent input earlier member value.kind parent := by
              cases atKind : value.kind
              all_goals rw [atKind] at chosenKind
              all_goals
                obtain ⟨_, needsParentAt⟩ := Prod.mk.inj (Result.ok_injective chosenKind)
                rw [← needsParentAt] at linkAt
                unpack_member linkAt
              all_goals try
                have noneAt := Sum.inl.inj (Result.ok_injective linkAt)
                cases noneAt
                exact rfl
              case Recursor =>
                obtain ⟨key, keyAt, linkAt⟩ := bind_eq_ok linkAt
                cases key
                all_goals unpack_member linkAt
                all_goals try
                  obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                  cases Result.ok_injective linkAt
                case Str key suffix =>
                  obtain ⟨found, lookup, linkAt⟩ := bind_eq_ok linkAt
                  obtain ⟨selected, required, linkAt⟩ := bind_eq_ok linkAt
                  cases selected with
                  | Err err =>
                    unpack_member linkAt
                    obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                    cases Result.ok_injective linkAt
                  | Ok index =>
                    have atParent := Sum.inl.inj (Result.ok_injective linkAt)
                    cases found with
                    | none =>
                      unfold core.option.Option.ok_or at required
                      cases Result.ok_injective required
                    | some expected =>
                      unfold core.option.Option.ok_or at required
                      cases core.result.Result.Ok.inj (Result.ok_injective required)
                      exact ⟨key, suffix, index, keyAt, lookup, atParent.symm⟩
            unpack_member call
            obtain ⟨flagEnd, flagAt, call⟩ := bind_eq_ok call
            obtain ⟨parentResult, parentAt, call⟩ := bind_eq_ok call
            have parentWritten := member_parent_written (encoder := nextEncoder) (payload := payload) parentAt flagAt
            cases parentResult with
            | inr rejected =>
              rcases rejected with ⟨status, _, _, _⟩
              cases status <;> simp only [bind_ok] at call <;>
                cases Result.ok_injective call <;> exact parentWritten
            | inl parentEnd =>
              unpack_member call
              obtain ⟨⟨status, arityEnd⟩, arityAt, call⟩ := bind_eq_ok call
              cases status with
              | Err err =>
                simp only [bind_ok] at call
                cases Result.ok_injective call
                trivial
              | Ok _ =>
                unpack_member call
                obtain ⟨⟨written, _, _⟩, payloadAt, call⟩ := bind_eq_ok call
                cases written with
                | Err err =>
                  simp only [bind_ok] at call
                  cases Result.ok_injective call
                  trivial
                | Ok _ =>
                  unpack_member call
                  obtain ⟨⟨_, _⟩, registered, call⟩ := bind_eq_ok call
                  simp only [bind_ok] at call
                  exact member_writes_cons selected (ih _ _ _ _ _ _ _ _ _ _ _ call)
                    (fun final outDir outPayload rest =>
                      .cons fetched spelling relocated namedAt displayAt parentOf parentWritten arityAt payloadAt registered rest)
  · rename_i done
    cases Result.ok_injective call
    have past : names.val.length ≤ index.val := by
      have bounds := le_of_not_gt done
      change (Slice.len names).val ≤ index.val at bounds
      simpa only [Slice.len_val] using bounds
    change MemberWrites _ _ _ _ _ _ _ _ _ _
    rw [List.drop_eq_nil_of_le past]
    exact .nil

/-- The committed block emits its submitted members in physical directory order. -/
theorem write_block_members {input : parse.Input} {names : Slice U32}
    {address : Array U8 32#usize} {encoder final : parse.artifact.arena.Encoder}
    {directory payload outputDirectory outputPayload : parse.artifact.wire.Writer}
    (call : parse.artifact.decls.write_block input names address encoder directory payload =
      Result.ok (.Ok (), final, outputDirectory, outputPayload)) :
    ∃ header earlier,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
        U32 Usize rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok earlier ∧
      MemberWrites input earlier 0#usize encoder { bytes := header } payload names.val final outputDirectory
        outputPayload := by
  obtain ⟨first, row, kind, group, _, _, _, header, earlier, _, _, _, _, _, _, _, empty, result, loop, returned⟩ :=
    write_block_header call
  have members := write_block_loop_members names input encoder { bytes := header } payload
    { row with kind } group earlier 0#usize first encoder.input result loop
  cases result with
  | inl stopped =>
    cases Result.ok_injective returned
    exact members.elim
  | inr final =>
    rcases final with ⟨_, _, _⟩
    cases Result.ok_injective returned
    exact ⟨header, earlier, empty, by simpa only [memberWritesResult, show (0#usize).val = 0 from rfl, List.drop_zero] using members⟩

theorem writer_flag_bytes {before after : parse.artifact.wire.Writer} {flag : Bool}
    (written : before.flag flag = Result.ok after) :
    writerBytes after = writerBytes before ++ [if flag then 1 else 0] := by
  cases flag
  · have write : before.byte 0#u8 = Result.ok after := by
      simpa [parse.artifact.wire.Writer.flag, core.convert.num.FromU8Bool.from, lift, bind_ok] using written
    simp [writerBytes, write_byte_bytes write]
  · have write : before.byte 1#u8 = Result.ok after := by
      simpa [parse.artifact.wire.Writer.flag, core.convert.num.FromU8Bool.from, lift, bind_ok] using written
    simp [writerBytes, write_byte_bytes write]

private theorem ParentWrite.decoded {parent : Option Usize} {before after : parse.artifact.wire.Writer}
    (write : ParentWrite parent before after) :
    ∃ bytes,
      writerBytes after = writerBytes before ++ bytes ∧
      ∀ tail, reads (do
        let hasParent ← readFlag
        if hasParent then Option.some <$> readU32 else pure Option.none)
        (bytes ++ tail) (parent.map UScalar.val) tail := by
  cases write with
  | none flag =>
    exact ⟨[0], by simpa using writer_flag_bytes flag, fun _ => rfl⟩
  | @some before flagEnd after index word flag narrowed written =>
    let bytes := ((core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val)
    have hbytes : writerBytes after = writerBytes flagEnd ++ bytes := by
      simp only [writerBytes, write_u32_bytes written, List.map_append, bytes]
    have lengthEq := index32_value narrowed
    refine ⟨1 :: bytes, ?_, ?_⟩
    · rw [hbytes, writer_flag_bytes flag, List.append_assoc]
      rfl
    · intro tail
      have readWord := writer_u32_fields written tail
      simp only [hbytes, List.drop_left, reads] at readWord
      simp only [List.cons_append, reads, readFlag, readByte, Bind.bind, StateT.bind,
        Pure.pure, StateT.pure, Functor.map, StateT.map, Option.bind_some, ↓reduceIte,
        Option.map_some, readWord, lengthEq]

/-- The directory member's name and parent refer to the same committed row
as its payload and parameter count. -/
def DirectoryMemberWritten (input : parse.Input) (key : U32) (field : DirMember) : Prop :=
  ∃ (row : env.Decl) (display : U32) (e e' : parse.artifact.arena.Encoder) (ref : parse.artifact.wire.Row)
    (earlier : EarlierMembers) (parent : Option Usize),
    env.Environment.get input.env key = Result.ok (.Ok row) ∧
    parse.views.Input.committed_display_name input key = Result.ok display ∧
    e.name display = Result.ok (.Ok ref, e') ∧
    MemberParent input earlier key row.kind parent ∧
    field.display = wireRow ref ∧ field.parent = parent.map UScalar.val ∧
    field.arity = row.params.val.length

/-- The emitted group and every member are read from this block's original
vector at the writer's closed input. -/
def DirectoryBlockWritten (input : parse.Input) (members : List U32) (block : DirBlock) : Prop :=
  (∃ (key : U32) (row : env.Decl) (group : parse.artifact.decls.Group),
    members[0]? = some key ∧ env.Environment.get input.env key = Result.ok (.Ok row) ∧
    pendingGroup row = Result.ok group ∧ block.group = groupView group) ∧
  List.Forall₂ (DirectoryMemberWritten input) members block.members

/-- Every emitted member is decoded by the independent parser, in the order
of the source member vector and with the exact emitted arity and parent. -/
theorem MemberWrites.decoded {input earlier index encoder directory payload members final outDir outPayload}
    (writes : MemberWrites input earlier index encoder directory payload members final outDir outPayload) :
    ∃ bytes fields,
      writerBytes outDir = writerBytes directory ++ bytes ∧
      members.length * 13 ≤ bytes.length ∧ fields.length = members.length ∧
      (∀ suffix, reads (readMany members.length readDirMember) (bytes ++ suffix) fields suffix) ∧
      List.Forall₂ (DirectoryMemberWritten input) members fields := by
  induction writes with
  | nil => exact ⟨[], [], by simp, by simp, rfl, (fun _ => rfl), .nil⟩
  | @cons earlier index encoder directory payload nextEncoder nextDirectory nextPayload final outDir outPayload
      member members row display named reference displayEnd parent parentEnd prior nextEarlier
      fetched spelling _ namedAt displayAt parentOf parentAt arityAt _ _ _ ih =>
    obtain ⟨rest, fields, outBytes, lower, count, parsedRest, writtenMembers⟩ := ih
    obtain ⟨parentBytes, parentOutput, parsedParent⟩ := parentAt.decoded
    obtain ⟨arity, ordinal, arityWord⟩ := written_count_word arityAt
    let rowBytes := ((core.num.U32.to_le_bytes reference.slot).val ++
      (core.num.U32.to_le_bytes reference.index).val).map (fun b => UInt8.ofNat b.val)
    let arityBytes := (core.num.U32.to_le_bytes arity).val.map (fun b => UInt8.ofNat b.val)
    have displayOutput : writerBytes displayEnd = writerBytes directory ++ rowBytes := by
      simp only [writerBytes, write_row_bytes displayAt, List.map_append, rowBytes]
    have arityOutput : writerBytes nextDirectory = writerBytes parentEnd ++ arityBytes := by
      simp only [writerBytes, write_u32_bytes arityWord, List.map_append, arityBytes]
    refine ⟨rowBytes ++ parentBytes ++ arityBytes ++ rest,
      ⟨wireRow reference, parent.map UScalar.val, arity.val⟩ :: fields, ?_, ?_, by simp [count], ?_, ?_⟩
    · rw [outBytes, arityOutput, parentOutput, displayOutput]
      simp only [List.append_assoc]
    · have parentWidth : 1 ≤ parentBytes.length := by
        cases parentBytes with
        | nil =>
          have bad := parsedParent ([] : List _)
          simp [reads, readFlag, readByte, Bind.bind, StateT.bind] at bad
        | cons => simp
      have rowWidth : rowBytes.length = 8 := by simp [rowBytes]
      have arityWidth : arityBytes.length = 4 := by simp [arityBytes]
      simp only [List.length_append, List.length_cons, rowWidth, arityWidth]
      omega
    · intro suffix
      have displayRead := readRow_of_raw (writer_row_fields displayAt
        (parentBytes ++ (arityBytes ++ (rest ++ suffix))))
      simp only [displayOutput, List.drop_left] at displayRead
      have parentRead := parsedParent (arityBytes ++ (rest ++ suffix))
      have arityRead := writer_u32_fields arityWord (rest ++ suffix)
      simp only [arityOutput, List.drop_left, reads] at arityRead
      have remaining := parsedRest suffix
      simp only [reads] at parentRead remaining
      have memberRead :
          reads readDirMember (rowBytes ++ (parentBytes ++ (arityBytes ++ (rest ++ suffix))))
            ⟨wireRow reference, parent.map UScalar.val, arity.val⟩ (rest ++ suffix) := by
        unfold reads readDirMember
        simp only [Bind.bind, StateT.bind, displayRead, Option.bind_some]
        -- The parent parser is the flag read followed by its optional ordinal.
        simp only [Bind.bind, StateT.bind] at parentRead
        cases hasFlag : readFlag (parentBytes ++ (arityBytes ++ (rest ++ suffix))) with
        | none => simp [hasFlag] at parentRead
        | some flag =>
          obtain ⟨flag, afterFlag⟩ := flag
          simp only [hasFlag, Option.bind_some] at parentRead
          cases flag
          · obtain ⟨parentEq, tailEq⟩ := Prod.mk.inj (Option.some.inj parentRead)
            simp [Bind.bind, StateT.bind, Pure.pure, StateT.pure, tailEq, arityRead, parentEq]
          · simp only [↓reduceIte] at parentRead
            cases found : readU32 afterFlag with
            | none => simp [Functor.map, StateT.map, found] at parentRead
            | some data =>
              obtain ⟨parentIndex, tail⟩ := data
              have returned : (some parentIndex, tail) =
                  (parent.map UScalar.val, arityBytes ++ (rest ++ suffix)) := by
                simpa [Functor.map, StateT.map, found] using parentRead
              have sides := Prod.mk.inj returned
              simp [Bind.bind, StateT.bind, Functor.map, StateT.map, found,
                sides.1, sides.2, arityRead, Pure.pure, StateT.pure]
      simp only [reads] at memberRead
      simp only [reads, List.length_cons, readMany, List.append_assoc, Bind.bind, StateT.bind, memberRead,
        remaining, Option.bind_some, Pure.pure, StateT.pure]
    · exact .cons ⟨row, display, encoder, named, reference, earlier, parent, fetched, spelling,
        namedAt, parentOf, rfl, rfl, by simpa only [alloc.vec.Vec.len_val] using index32_value ordinal⟩ writtenMembers


private def groupWireTag : parse.artifact.decls.Group → UInt8
  | .Single => 0
  | .Inductive => 1
  | .Unsafe => 2
  | .Partial => 3
  | .BootstrapInductive => 4

private theorem group_wire_tag_eq (g : parse.artifact.decls.Group) :
    UInt8.ofNat (IScalar.hcast .U8 g.read_discriminant).val = groupWireTag g := by
  cases g <;> simp [IScalar.hcast_val_eq, parse.artifact.decls.Group.read_discriminant,
    groupWireTag, UScalarTy.numBits]

private theorem group_wire_tag_injective : Function.Injective groupWireTag := by
  intro first second same
  cases first <;> cases second <;> simp_all [groupWireTag]

private theorem group_view_injective : Function.Injective groupView := by
  intro first second same
  cases first <;> cases second <;> cases same <;> rfl

private theorem group_byte_reads {group : parse.artifact.decls.Group} {tag : U8}
    (exactTag : IScalar.hcast .U8 (parse.artifact.decls.Group.read_discriminant group) = tag)
    (tail : WireBytes) : reads readGroup (UInt8.ofNat tag.val :: tail) (groupView group) tail := by
  rw [← exactTag, group_wire_tag_eq]
  cases group <;> rfl

/-- The two directory guards that use the catalogue's block boundaries and provenance. -/
def DirectoryGuards (tag : Provenance) (members : Slice U32)
    (start finish : parse.artifact.wire.Writer) : Prop :=
  ∀ group,
    (writerBytes finish)[(writerBytes start).length]? = some (groupWireTag group) →
    (groupView group = .single → members.val.length = 1) ∧
    (groupView group = .bootstrapInductive → tag = .stockBootstrap)

private theorem first_member_at {names : Slice U32} {key : U32} (selected : names.index_usize 0#usize = Result.ok key) :
    names.val[0]? = some key := by
  obtain ⟨within, value⟩ := slice_index_val selected
  have inRange : 0 < names.val.length := by
    simpa only [Slice.len_val, show (0#usize).val = 0 from rfl] using within
  refine List.getElem?_eq_some_iff.mpr ⟨inRange, ?_⟩
  simpa only [show (0#usize).val = 0 from rfl] using value.symm

/-- The selected head's classification discharges both independent directory
guards for a successfully emitted block. -/
theorem directoryGuards_of_pendingGroup {input : parse.Input} {names : Slice U32}
    {address : Array U8 32#usize} {encoder final : parse.artifact.arena.Encoder}
    {directory payload outDir outPayload : parse.artifact.wire.Writer} {tag : Provenance}
    (written : parse.artifact.decls.write_block input names address encoder directory payload =
      Result.ok (.Ok (), final, outDir, outPayload))
    (shape : ∀ key row group, names.val[0]? = some key →
      env.Environment.get input.env key = Result.ok (.Ok row) → pendingGroup row = Result.ok group →
      (group = .Single → names.val.length = 1) ∧ group ≠ .BootstrapInductive) :
    DirectoryGuards tag names directory outDir := by
  obtain ⟨first, row, kind, group, byte, tagEnd, countEnd, header, earlier,
    selected, fetched, classified, exactTag, wroteTag, counted, headerAt, _, result, ran, returned⟩ :=
    write_block_header written
  have valid := shape first row group (first_member_at selected) fetched classified
  have loop := write_block_loop_members names input encoder {bytes := header} payload
    {row with kind} group earlier 0#usize first encoder.input result ran
  cases result with
  | inl stopped =>
    cases Result.ok_injective returned
    exact loop.elim
  | inr out =>
    obtain ⟨enc, dir, pay⟩ := out
    cases Result.ok_injective returned
    simp only [memberWritesResult, show (0#usize).val = 0 from rfl, List.drop_zero] at loop
    obtain ⟨rest, _, appended, _, _, _, _⟩ := loop.decoded
    obtain ⟨count, _, countAt⟩ := written_count_word counted
    have atByte : (writerBytes dir)[(writerBytes directory).length]? = some (groupWireTag group) := by
      rw [appended]
      change (header.val.map (fun b => UInt8.ofNat b.val) ++ rest)[(writerBytes directory).length]? = _
      rw [headerAt, List.map_append]
      simp only [writerBytes, write_u32_bytes countAt, write_byte_bytes wroteTag,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rw [← group_wire_tag_eq, exactTag]
      rfl
    intro g selectedGroup
    have same := Option.some.inj (selectedGroup.symm.trans atByte)
    have groupEq : g = group := group_wire_tag_injective same
    subst g
    exact ⟨fun one => valid.1 (group_view_injective one),
      fun bootstrap => False.elim (valid.2 (group_view_injective bootstrap))⟩

/-- A block directory uses the actual count and digest of the producing call. -/
theorem write_block_directory_decoded {input : parse.Input} {names : Slice U32} {address : Array U8 32#usize}
    {encoder final : parse.artifact.arena.Encoder} {directory payload outDir outPayload : parse.artifact.wire.Writer}
    {tag : Provenance}
    (written : parse.artifact.decls.write_block input names address encoder directory payload =
      Result.ok (.Ok (), final, outDir, outPayload))
    (allowed : DirectoryGuards tag names directory outDir) :
    ∃ bytes block, writerBytes outDir = writerBytes directory ++ bytes ∧
      names.val.length = block.members.length ∧ 37 ≤ bytes.length ∧
      block.digest.toArray = (address.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      (∀ suffix, reads (readDirBlock tag) (bytes ++ suffix) block suffix) ∧
      DirectoryBlockWritten input names.val block := by
  obtain ⟨first, row, _, group, tagByte, tagEnd, countEnd, header, earlier,
    selected, fetched, classified, exactTag, wroteTag, counted, headerAt, _, result, ran, returned⟩ := write_block_header written
  obtain ⟨count, narrowed, countAt⟩ := written_count_word counted
  have countValue : count.val = names.val.length := by
    simpa only [Slice.len_val] using index32_value narrowed
  have nonempty : 0 < names.val.length := by
    have := (slice_index_val selected).1
    simpa only [Slice.len_val, show (0#usize).val = 0 from rfl] using this
  have m := write_block_loop_members names input encoder {bytes := header} payload
    _ group earlier 0#usize first encoder.input result ran
  cases result with
  | inl stopped =>
    cases Result.ok_injective returned
    exact m.elim
  | inr out =>
    obtain ⟨enc, dir, pay⟩ := out
    cases Result.ok_injective returned
    simp only [memberWritesResult, show (0#usize).val = 0 from rfl, List.drop_zero] at m
    obtain ⟨rest, members, appended, memberBytes, memberCount, membersAt, writtenMembers⟩ := m.decoded
    let countBytes := (core.num.U32.to_le_bytes count).val.map (fun b => UInt8.ofNat b.val)
    let digestBytes := address.val.map (fun b => UInt8.ofNat b.val)
    have digestLength : digestBytes.length = 32 := by simp [digestBytes]
    let digest : Digest := ⟨digestBytes.toArray, by simpa using digestLength⟩
    have countLength : countBytes.length = 4 := by simp [countBytes]
    have countOutput : writerBytes countEnd = writerBytes tagEnd ++ countBytes := by
      simp only [writerBytes, write_u32_bytes countAt, List.map_append, countBytes]
    let emitted := UInt8.ofNat tagByte.val :: (countBytes ++ digestBytes ++ rest)
    have output : writerBytes dir = writerBytes directory ++ emitted := by
      rw [appended]
      change (header.val.map (fun b => UInt8.ofNat b.val)) ++ rest = _
      rw [headerAt, List.map_append]
      change (writerBytes countEnd ++ digestBytes) ++ rest = _
      rw [countOutput]
      simp [emitted, writerBytes, write_byte_bytes wroteTag, List.append_assoc]
    have admissible := allowed group (by
      rw [output, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      change some (UInt8.ofNat tagByte.val) = some (groupWireTag group)
      rw [← exactTag, group_wire_tag_eq])
    obtain ⟨single, bootstrap⟩ := admissible
    refine ⟨emitted, ⟨groupView group, digest, members⟩, output, memberCount.symm, ?_, rfl, ?_,
      ⟨⟨first, row, group, first_member_at selected, fetched, classified, rfl⟩, writtenMembers⟩⟩
    · simp [emitted, countLength, digestLength]
      omega
    · intro suffix
      simp only [emitted, List.cons_append, List.append_assoc]
      have groupRead := group_byte_reads exactTag (countBytes ++ (digestBytes ++ (rest ++ suffix)))
      have word := writer_u32_fields countAt (digestBytes ++ (rest ++ suffix))
      simp only [countOutput, List.drop_left] at word
      have countRead : reads (readCount 13) (countBytes ++ (digestBytes ++ (rest ++ suffix)))
          names.val.length (digestBytes ++ (rest ++ suffix)) := by
        have fits : names.val.length ≤ (digestBytes ++ (rest ++ suffix)).length / 13 := by
          apply (Nat.le_div_iff_mul_le (by decide : 0 < 13)).2
          simp only [List.length_append]
          omega
        simp [reads, readCount, reads] at word ⊢
        simp [word, countValue, guard, show names.val.length ≤
          (digestBytes.length + (rest.length + suffix.length)) / 13 by simpa using fits]
      have digestRead : reads readDigest (digestBytes ++ (rest ++ suffix)) digest (rest ++ suffix) := by
        have bound : 32 ≤ (digestBytes ++ (rest ++ suffix)).length := by simp [digestLength]
        simp only [reads, readDigest, bound, ↓reduceDIte]
        have take : (digestBytes ++ (rest ++ suffix)).take 32 = digestBytes := by
          rw [← digestLength, List.take_left]
        have drop : (digestBytes ++ (rest ++ suffix)).drop 32 = rest ++ suffix := by
          rw [← digestLength, List.drop_left]
        simp [drop, digest, take]
      have memberRead := membersAt suffix
      simp only [reads] at groupRead countRead digestRead memberRead
      have one : (guard (groupView group = .single → names.val.length = 1) : Leap.EndStatement.ModuleWire.Field Unit) = pure () :=
        ite_eq_left single
      have boot : (guard (groupView group = .bootstrapInductive → tag = .stockBootstrap) : Leap.EndStatement.ModuleWire.Field Unit) =
          pure () := ite_eq_left bootstrap
      have positive : (guard (0 < names.val.length) : Leap.EndStatement.ModuleWire.Field Unit) = pure () := ite_eq_left nonempty
      simp only [reads, readDirBlock, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
        groupRead, countRead, Option.bind_some]
      rw [one, boot, positive]
      simp only [Pure.pure, StateT.pure, Option.bind_some, digestRead, memberRead]


end Layered.Check.ModuleCodec
