import Layered.Check.ModuleBinds
import Layered.Check.ModuleTableDecode
import Layered.Check.MapJournal
import Layered.Check.EnvInsert
import Layered.Check.ModuleNameFrame

/-! # Directory block headers at their wire cursors -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Check (SetMem)
open Leap.Refinement.Models (vec_push_val vec_index_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

def groupView : parse.artifact.decls.Group → BlockGroup
  | .Single => .single
  | .Inductive => .inductive
  | .Unsafe => .unsafe
  | .Partial => .partial
  | .BootstrapInductive => .bootstrapInductive

theorem reader_group_fields {r r' : parse.artifact.wire.Reader}
    {provenance : parse.artifact.manifest.Provenance} {group : parse.artifact.decls.Group}
    (call : parse.artifact.decls.Group.read r provenance = Result.ok (.Ok group, r')) :
    reads readGroup (remainingBytes r) (groupView group) (remainingBytes r') ∧
      (group = .BootstrapInductive → provenance = .StockBootstrap) := by
  unfold parse.artifact.decls.Group.read at call
  obtain ⟨⟨field, tail⟩, byteRead, call⟩ := bind_eq_ok call
  cases field with
  | Err _ => cases Result.ok_injective call
  | Ok byte =>
    have read := reader_byte_fields byteRead
    change readByte (remainingBytes r) = some (UInt8.ofNat byte.val, remainingBytes tail) at read
    change (match byte with
      | 0#uscalar => Result.ok (core.result.Result.Ok parse.artifact.decls.Group.Single, tail)
      | 1#uscalar => Result.ok (core.result.Result.Ok parse.artifact.decls.Group.Inductive, tail)
      | 2#uscalar => Result.ok (core.result.Result.Ok parse.artifact.decls.Group.Unsafe, tail)
      | 3#uscalar => Result.ok (core.result.Result.Ok parse.artifact.decls.Group.Partial, tail)
      | 4#uscalar => _
      | _ => _) = _ at call
    split at call
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨bootstrap, test, call⟩ := bind_eq_ok call
      cases bootstrap with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      | true =>
        simp only [↓reduceIte] at call
        obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        cases core.result.Result.Ok.inj checked
        refine ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl, ?_⟩
        intro _
        cases provenance <;>
          simp [parse.artifact.manifest.Provenance.Insts.CoreCmpPartialEqProvenance.eq,
            parse.artifact.manifest.Provenance.read_discriminant] at test ⊢
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call

private abbrev ReservedKeys :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev DirectoryBlockReturn :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.decls.Directory ×
    parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows × ReservedKeys × ReservedKeys

private abbrev DirectoryLoopReturn :=
  DirectoryBlockReturn ⊕ (parse.artifact.decls.Directory × parse.Input ×
    parse.artifact.wire.Reader × parse.artifact.arena.Rows × ReservedKeys × ReservedKeys)

private def finishDirectoryBlock : DirectoryLoopReturn → Result DirectoryBlockReturn
  | .inl stopped => Result.ok stopped
  | .inr (directory, input, reader, rows, reserved) => Result.ok (.Ok (), directory, input, reader, rows, reserved)

/-- A successful directory block enters the member loop after the actual group,
count and block digest, with the old declaration length as its base index. -/
theorem directory_block_header {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' children children' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved children block provenance =
      Result.ok (.Ok (), after, input', tail, rows', reserved', children')) :
    ∃ (group : parse.artifact.decls.Group) (size : Usize) (digest : Digest)
      (wireAddress : Array U8 32#usize) (addressBytes : Slice U8)
      (rGroup rCount rDigest : parse.artifact.wire.Reader)
      (groups : alloc.vec.Vec parse.artifact.decls.Group) (sizes : alloc.vec.Vec Usize)
      (result : DirectoryLoopReturn),
      reads readGroup (remainingBytes r) (groupView group) (remainingBytes rGroup) ∧
      reads (readCount 13) (remainingBytes rGroup) size.val (remainingBytes rCount) ∧
      0 < size.val ∧ (group = .Single → size.val = 1) ∧
      (group = .BootstrapInductive → provenance = .StockBootstrap) ∧
      reads readDigest (remainingBytes rCount) digest (remainingBytes rDigest) ∧
      digest.toArray = (addressBytes.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 addressBytes = Result.ok (.Ok wireAddress) ∧
      groups.val = prior.groups.val ++ [group] ∧ sizes.val = prior.sizes.val ++ [size] ∧
      parse.artifact.decls.Directory.read_block_loop imported { prior with groups := groups, sizes := sizes }
        input rDigest rows reserved children block provenance group size wireAddress (alloc.vec.Vec.len rows.declarations)
        0#usize .Single rGroup.remaining rCount.remaining = Result.ok result ∧
      finishDirectoryBlock result = Result.ok (.Ok (), after, input', tail, rows', reserved', children') := by
  unfold parse.artifact.decls.Directory.read_block at call
  obtain ⟨⟨groupResult, rGroup⟩, readGroup, call⟩ := bind_eq_ok call
  cases groupResult with
  | Err _ => cases Result.ok_injective call
  | Ok group =>
    obtain ⟨⟨sizeResult, rCount⟩, readSize, call⟩ := bind_eq_ok call
    cases sizeResult with
    | Err _ => cases Result.ok_injective call
    | Ok size =>
      change (if size = 0#usize then _ else _) = _ at call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      · rename_i nonempty
        obtain ⟨single, isSingle, call⟩ := bind_eq_ok call
        have singleIff : single = true ↔ group = .Single := by
          have same := Result.ok_injective isSingle
          cases group <;> simp [parse.artifact.decls.Group.read_discriminant] at same ⊢ <;> simp [← same]
        obtain ⟨step, sizeCheck, call⟩ := bind_eq_ok call
        have ready : step = .inl rCount ∧ (single = true → size.val = 1) := by
          cases single with
          | false => exact ⟨(Result.ok_injective sizeCheck).symm, by simp⟩
          | true =>
            simp only [↓reduceIte] at sizeCheck
            split at sizeCheck
            · obtain ⟨_, _, failed⟩ := bind_eq_ok sizeCheck
              cases (Result.ok_injective failed).symm
              cases Result.ok_injective call
            · rename_i one
              exact ⟨(Result.ok_injective sizeCheck).symm, fun _ => by simpa using one⟩
        obtain ⟨rfl, singletonSize⟩ := ready
        obtain ⟨⟨addressResult, rDigest⟩, readAddress, call⟩ := bind_eq_ok call
        cases addressResult with
        | Err _ => cases Result.ok_injective call
        | Ok addressBytes =>
          change (core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 addressBytes >>= _) = _ at call
          obtain ⟨address, converted, call⟩ := bind_eq_ok call
          change (core.result.Result.map_err
            parse.artifact.decls.Directory.read_block.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorShared0Str
            address () >>= _) = _ at call
          obtain ⟨checkedAddress, mapped, call⟩ := bind_eq_ok call
          cases checkedAddress with
          | Err _ =>
            obtain ⟨_, _, failed⟩ := bind_eq_ok call
            cases Result.ok_injective failed
          | Ok wireAddress =>
            cases address with
            | Err _ =>
              unfold core.result.Result.map_err at mapped
              obtain ⟨_, _, failed⟩ := bind_eq_ok mapped
              cases Result.ok_injective failed
            | Ok a =>
              have same : a = wireAddress := core.result.Result.Ok.inj (Result.ok_injective mapped)
              subst a
              simp only [mapped, bind_tc_ok] at call
              change (alloc.vec.Vec.push prior.groups group >>= _) = _ at call
              obtain ⟨groups, pushGroup, call⟩ := bind_eq_ok call
              obtain ⟨sizes, pushSize, call⟩ := bind_eq_ok call
              obtain ⟨result, loop, call⟩ := bind_eq_ok call
              obtain ⟨groupRead, bootstrap⟩ := reader_group_fields readGroup
              obtain ⟨digest, bytesEq, readDigest⟩ := reader_digest_fields readAddress
              have nz : 0 < size.val := Nat.pos_of_ne_zero
                (fun h => nonempty (UScalar.eq_of_val_eq h))
              have finish : finishDirectoryBlock result = Result.ok (.Ok (), after, input', tail, rows', reserved', children') := by
                cases result with
                | inl stopped => exact call
                | inr value =>
                  rcases value with ⟨d, i, r, rows, reserved⟩
                  exact call
              exact ⟨group, size, digest, wireAddress, addressBytes, rGroup, rCount, rDigest, groups, sizes, result,
                groupRead, reader_count_fields (by decide) readSize, nz,
                (fun h => singletonSize (singleIff.mpr h)),
                bootstrap, readDigest, bytesEq, converted, vec_push_val pushGroup, vec_push_val pushSize, loop, finish⟩

private inductive DirectoryParentFields :
    parse.artifact.wire.Reader → Option Nat → parse.artifact.wire.Reader → Prop
  | none {r tail} (flag : r.flag = Result.ok (.Ok false, tail)) : DirectoryParentFields r none tail
  | some {r mid tail word} (flag : r.flag = Result.ok (.Ok true, mid)) (parent : mid.u32 = Result.ok (.Ok word, tail)) :
      DirectoryParentFields r (some word.val) tail

private theorem directory_member_fields {r r₁ r₂ r₃ : parse.artifact.wire.Reader}
    {ref : parse.artifact.wire.Row} {arity : U32} {parent : Option Nat}
    (row : r.row = Result.ok (.Ok ref, r₁)) (readParent : DirectoryParentFields r₁ parent r₂)
    (readArity : r₂.u32 = Result.ok (.Ok arity, r₃)) :
    reads readDirMember (remainingBytes r)
      ⟨⟨UInt32.ofNat ref.slot.val, UInt32.ofNat ref.index.val⟩, parent, arity.val⟩ (remainingBytes r₃) := by
  have display := reader_row_fields row
  have arity := reader_u32_fields readArity
  cases readParent with
  | none flag =>
    have flag := reader_flag_fields flag
    simp only [reads] at display flag arity
    simp [reads, readDirMember, readRow, Bind.bind, StateT.bind, Pure.pure, StateT.pure, display, flag, arity]
  | some flag parent =>
    have flag := reader_flag_fields flag
    have parent := reader_u32_fields parent
    simp only [reads] at display flag parent arity
    simp [reads, readDirMember, readRow, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure, display, flag, parent, arity]

open Lean Elab Tactic Meta in
elab "directory_next_bind" h:ident : tactic => withMainContext do
  let type ← inferType (mkFVar (← getFVarId h))
  let some (_, lhs, _) := type.eq? | throwError "expected a call equation"
  unless lhs.getAppFn.isConstOf ``Aeneas.Std.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a monadic bind"

/-- Physical member fields in the order in which the directory reserves them. -/
structure DirectoryMemberRead where
  key : U32
  display : U32
  generated : Bool
  arity : Usize
  digest : Array U8 32#usize
  member : U32
  wire : DirMember

/-- The generated flag and arity are the fields written at the same member
as the wire name. That reference resolves against the recorded name table. -/
def DirectoryMemberFields (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (member : DirectoryMemberRead) : Prop :=
  member.wire.parent.isSome = member.generated ∧ member.wire.arity = member.arity.val ∧
  ∃ ref, member.wire.display = wireRow ref ∧
    parse.artifact.arena.resolve ref rows imported .Names = Result.ok (.Ok member.display)

private theorem DirectoryMemberFields.declarations {rows : parse.artifact.arena.Rows}
    {decls : alloc.vec.Vec U32} {imported : Slice parse.artifact.InstalledRows} {member : DirectoryMemberRead} :
    DirectoryMemberFields { rows with declarations := decls } imported member ↔
      DirectoryMemberFields rows imported member := by
  rfl

/-- The reservation set enforces distinct receiver keys across the entire directory. -/
def DirectoryKeysFresh (reserved : ReservedKeys) (keys : List U32) : Prop :=
  keys.Nodup ∧ ∀ key ∈ keys, Layered.Check.setMem reserved key = false

/-- Directory decoding reserves keys and interns names while retaining the
effective declaration map and its saved masks. -/
def DirectoryRowFrame (before after : parse.Input) (keys : List U32) : Prop :=
  DeclarationFrame before after ∧
  ∀ key ∈ keys, Leap.EndStatement.lookupDeclInMap before.env.decls key = Result.ok none

private theorem DirectoryRowFrame.append {before middle after : parse.Input} {left right : List U32}
    (first : DirectoryRowFrame before middle left) (rest : DirectoryRowFrame middle after right) :
    DirectoryRowFrame before after (left ++ right) := by
  refine ⟨first.1.trans rest.1, ?_⟩
  intro key found
  rcases List.mem_append.mp found with inLeft | inRight
  · exact first.2 key inLeft
  · simpa only [first.1.1.1] using rest.2 key inRight

/-- Directory reservation keeps the term store and the level operands decoded by the tables. -/
abbrev DirectoryReserveFrame (before after : parse.Input) (rows result : parse.artifact.arena.Rows)
    (keys : List U32) : Prop :=
  DirectoryRowFrame before after keys ∧ after.t = before.t ∧
    result.levels = rows.levels ∧ result.level_parameters = rows.level_parameters ∧
    result.names = rows.names ∧ result.terms = rows.terms

private theorem DirectoryReserveFrame.append {before middle after : parse.Input}
    {rows next result : parse.artifact.arena.Rows} {left right : List U32}
    (first : DirectoryReserveFrame before middle rows next left)
    (rest : DirectoryReserveFrame middle after next result right) :
    DirectoryReserveFrame before after rows result (left ++ right) :=
  ⟨first.1.append rest.1, rest.2.1.trans first.2.1,
    rest.2.2.1.trans first.2.2.1, rest.2.2.2.1.trans first.2.2.2.1,
    rest.2.2.2.2.1.trans first.2.2.2.2.1, rest.2.2.2.2.2.trans first.2.2.2.2.2⟩

private theorem directory_key_absent {input : env.Environment} {key : U32}
    {map : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (mapAt : env.Environment.impl.decls input = Result.ok map)
    (absent : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord map key = Result.ok false) :
    Leap.EndStatement.lookupDeclInMap input.decls key = Result.ok none := by
  cases Result.ok_injective mapAt
  unfold storage.Map.contains_key at absent
  obtain ⟨row, lookup, verdict⟩ := bind_eq_ok absent
  cases row with
  | none => exact lookup
  | some _ => cases Result.ok_injective verdict

private theorem DirectoryKeysFresh.append {before after : ReservedKeys} {left right : List U32}
    (freshLeft : DirectoryKeysFresh before left) (freshRight : DirectoryKeysFresh after right)
    (inserted : ∀ key ∈ left, Layered.Check.setMem after key = true)
    (preserved : ∀ key, Layered.Check.setMem before key = true → Layered.Check.setMem after key = true) :
    DirectoryKeysFresh before (left ++ right) := by
  refine ⟨List.nodup_append.mpr ⟨freshLeft.1, freshRight.1, ?_⟩, ?_⟩
  · intro key inLeft other inRight same
    subst other
    have conflict := freshRight.2 key inRight
    rw [inserted key inLeft] at conflict
    contradiction
  · intro key present
    rcases List.mem_append.mp present with inLeft | inRight
    · exact freshLeft.2 key inLeft
    · apply Bool.eq_false_of_not_eq_true
      intro taken
      have conflict := freshRight.2 key inRight
      rw [preserved key taken] at conflict
      contradiction

private def DirectoryKeysAdded (before after : ReservedKeys) (keys : List U32) : Prop :=
  DirectoryKeysFresh before keys ∧
  (∀ key ∈ keys, Layered.Check.setMem after key = true) ∧
  (∀ key, Layered.Check.setMem before key = true → Layered.Check.setMem after key = true)

/-- The membership change from reserving precisely the given keys. -/
def DirectoryKeysExact (before after : ReservedKeys) (keys : List U32) : Prop :=
  ∀ key, SetMem after key ↔ SetMem before key ∨ key ∈ keys

private theorem DirectoryKeysExact.cons {before middle after : ReservedKeys} {key : U32}
    {keys : List U32} (first : DirectoryKeysExact before middle ([key]))
    (rest : DirectoryKeysExact middle after keys) :
    DirectoryKeysExact before after (key :: keys) := by
  intro selected
  rw [rest selected, first selected]
  simp only [List.mem_cons, List.not_mem_nil, false_or, or_assoc]

private theorem directory_reservation_fields {before after : ReservedKeys} {key : U32}
    (call : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher before key = Result.ok (true, after)) :
    DirectoryKeysAdded before after ([key]) ∧ DirectoryKeysExact before after ([key]) := by
  have membership := Layered.Check.hs_insert _ _ _ Layered.Check.lawfulEq_u32 call
  unfold std.collections.hash.set.HashSet.insert at call
  obtain ⟨⟨old, table⟩, insertAt, call⟩ := bind_eq_ok call
  have previous := (Layered.Check.hm_insert _ _ _ Layered.Check.lawfulEq_u32 insertAt).2
  have accepted : old.isNone = true := (Prod.mk.inj (Result.ok_injective call)).1
  have fresh : DirectoryKeysAdded before after ([key]) := by
    refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
    · intro k present
      have same : k = key := by simpa using present
      subst k
      unfold Layered.Check.setMem
      rw [← previous]
      cases old <;> simp_all
    · intro k present
      have same : k = key := by simpa using present
      subst k
      simp [membership]
    · intro k present
      by_cases same : k = key
      · subst k
        simp [membership]
      · simp [membership, Function.update_of_ne same, present]

  refine ⟨fresh, ?_⟩
  intro q
  unfold SetMem
  have values := Layered.Check.hashmap_insert _ _ _ Layered.Check.lawfulEq_u32 insertAt
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  change q ∈ table.contents.entries.map Prod.fst ↔ _
  rw [values, Layered.Check.put_mem]
  simp only [List.mem_singleton, or_comm]

private theorem DirectoryKeysAdded.cons {before middle after : ReservedKeys} {key : U32} {keys : List U32}
    (head : DirectoryKeysAdded before middle ([key])) (rest : DirectoryKeysAdded middle after keys) :
    DirectoryKeysAdded before after (key :: keys) := by
  refine ⟨head.1.append rest.1 head.2.1 head.2.2, ?_, fun k old => rest.2.2 k (head.2.2 k old)⟩
  intro k present
  rcases List.mem_cons.mp present with rfl | later
  · exact rest.2.2 k (head.2.1 k (by simp))
  · exact rest.2.1 k later

/-- The selected name builder, with reads from both parent columns for a generated name. -/
inductive DirectoryNameRead (s : parse.Input) (displays keys : List U32) (start : Usize)
    (position : Nat) (display key : U32) : Option Nat → parse.Input → Prop
  | replay {out} (run : parse.views.Input.replay_declaration_name s display = .ok (key, out)) :
      DirectoryNameRead s displays keys start position display key none out
  | generated {row : U32} {expected actual part ev} (earlier : row.val < position)
      (displayAt : displays[(start.wrapping_add (UScalar.cast .Usize row)).val]? = some expected)
      (keyAt : keys[(start.wrapping_add (UScalar.cast .Usize row)).val]? = some actual)
      (readKey : s.env.name_key display = .ok (.Str expected part))
      (run : s.env.str_name actual part = .ok (key, ev)) :
      DirectoryNameRead s displays keys start position display key (some row.val) { s with env := ev }

/-- The ordered name-building calls of a block, including the relocation check on each result. -/
inductive DirectoryPlacementSteps (start : Usize) :
    parse.Input → List U32 → List U32 → Nat → List DirectoryMemberRead → parse.Input → Prop
  | nil {s displays keys position} : DirectoryPlacementSteps start s displays keys position ([] : List DirectoryMemberRead) s
  | cons {s out final displays keys position member tail}
      (nonzero : member.display ≠ 0#u32)
      (noCopy : parse.views.Input.artifact_has_copy_component s member.display = .ok false)
      (nameAt : DirectoryNameRead s displays keys start position member.display member.key member.wire.parent out)
      (relocated : parse.artifact.decls.check_relocation out member.display member.key = .ok (.Ok ()))
      (following : DirectoryPlacementSteps start out (displays ++ [member.display]) (keys ++ [member.key])
        (position + 1) tail final) :
      DirectoryPlacementSteps start s displays keys position (member :: tail) final

/-- The selected display handle resolves in the unchanged local name column or
in an imported table. -/
def DirectoryDisplayRead (names : alloc.vec.Vec U32) (imported : Slice parse.artifact.InstalledRows)
    (display : U32) : Prop :=
  ∃ (reference : parse.artifact.wire.Row) (rows : parse.artifact.arena.Rows),
    rows.names = names ∧ parse.artifact.arena.resolve reference rows imported .Names = .ok (.Ok display)

/-- The name writes before a directory member loop returns an error. A last name may
have been interned even when its relocation or the rest of the member was rejected. -/
inductive DirectoryNameEffects (imported : Slice parse.artifact.InstalledRows) (names : alloc.vec.Vec U32)
    (start : Usize) : parse.Input → List U32 → List U32 → Nat → parse.Input → Prop
  | nil {s displays keys position} : DirectoryNameEffects imported names start s displays keys position s
  | last {s out displays keys position display key parent}
      (displayAt : DirectoryDisplayRead names imported display)
      (nameAt : DirectoryNameRead s displays keys start position display key parent out) :
      DirectoryNameEffects imported names start s displays keys position out
  | cons {s out final displays keys position display key parent}
      (displayAt : DirectoryDisplayRead names imported display)
      (nameAt : DirectoryNameRead s displays keys start position display key parent out)
      (following : DirectoryNameEffects imported names start out (displays ++ [display]) (keys ++ [key])
        (position + 1) final) :
      DirectoryNameEffects imported names start s displays keys position final

private theorem directoryGeneratedName {s : parse.Input} {d k : List U32}
    {start : Usize} {position : Nat} {display key row expected before actual : U32}
    {part : alloc.sync.Arc Str} {ev : env.Environment}
    (run : s.env.str_name actual part.deref = .ok (key, ev))
    (nameAt : s.env.name_key display = .ok (.Str before part)) (same : before = expected)
    (earlier : row.val < position)
    (displayAt : d[(start.wrapping_add (UScalar.cast .Usize row)).val]? = some expected)
    (keyAt : k[(start.wrapping_add (UScalar.cast .Usize row)).val]? = some actual) :
    DirectoryNameRead s d k start position display key (some row.val) { s with env := ev } := by
  subst before
  exact .generated earlier displayAt keyAt nameAt run

private theorem generatedNameBeforeMember {s : parse.Input} {d k : List U32}
    {start index : Usize} {display key row expected before actual : U32}
    {part : alloc.sync.Arc Str} {ev : env.Environment}
    (run : s.env.str_name actual part.deref = .ok (key, ev))
    (nameAt : s.env.name_key display = .ok (.Str before part)) (same : before = expected)
    (earlier : ¬ (UScalar.cast .Usize row) ≥ index)
    (displayAt : d[(start.wrapping_add (UScalar.cast .Usize row)).val]? = some expected)
    (keyAt : k[(start.wrapping_add (UScalar.cast .Usize row)).val]? = some actual) :
    DirectoryNameRead s d k start index.val display key (some row.val) { s with env := ev } :=
  directoryGeneratedName run nameAt same (by scalar_tac) displayAt keyAt

private theorem indexGet {v : alloc.vec.Vec U32} {i : Usize} {value : U32}
    (call : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = .ok value) :
    v.val[i.val]? = some value := by
  obtain ⟨inside, hit⟩ := vec_index_val call
  exact List.getElem?_eq_some_iff.mpr ⟨inside, hit.symm⟩

private def directoryMemberResult (imported : Slice parse.artifact.InstalledRows) (input : parse.Input)
    (reader : parse.artifact.wire.Reader)
    (prior : parse.artifact.decls.Directory) (rows : parse.artifact.arena.Rows)
    (reserved : ReservedKeys) (block : U32) (address : Array U8 32#usize) (start : Usize) (first count : Nat) :
    DirectoryLoopReturn → Prop
  | .inl (.Err _, _, output, _, _, _) =>
    DirectoryNameEffects imported rows.names start input prior.display.val rows.declarations.val first output
  | .inl (.Ok (), _, _, _, _, _) => False
  | .inr (directory, output, tail, installed, final, _) =>
    ∃ (members : List DirMember) (placed : List DirectoryMemberRead),
      members.length = count ∧
      reads (readMany count readDirMember) (remainingBytes reader) members (remainingBytes tail) ∧
      placed.map (fun p : DirectoryMemberRead => p.member.val) = List.range' first count ∧
      (∀ p ∈ placed, p.digest = address) ∧
      installed.declarations.val = rows.declarations.val ++ placed.map (·.key) ∧
      directory.display.val = prior.display.val ++ placed.map (·.display) ∧
      directory.generated.val = prior.generated.val ++ placed.map (·.generated) ∧
      directory.arities.val = prior.arities.val ++ placed.map (·.arity) ∧
      directory.blocks.val = prior.blocks.val ++ placed.map (fun _ => block) ∧
      directory.addresses.val = prior.addresses.val ++ placed.map (fun p => (p.digest, p.member)) ∧
      directory.groups.val = prior.groups.val ∧ directory.sizes.val = prior.sizes.val ∧
      placed.map (·.wire) = members ∧
      DirectoryKeysAdded reserved final (placed.map (·.key)) ∧
      (∀ member ∈ placed, DirectoryMemberFields rows imported member) ∧ installed.names = rows.names ∧
      DirectoryReserveFrame input output rows installed (placed.map (·.key)) ∧
      DirectoryKeysExact reserved final (placed.map (·.key)) ∧
      DirectoryPlacementSteps start input prior.display.val rows.declarations.val first placed output

-- The extracted loop uses the same member tail for generated and replayed names.
private abbrev DirectoryMemberStop :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × alloc.vec.Vec U32 × alloc.vec.Vec Usize ×
    alloc.vec.Vec U32 × alloc.vec.Vec Bool × parse.Input × parse.artifact.wire.Reader ×
    alloc.vec.Vec U32 × ReservedKeys × ReservedKeys

private abbrev DirectoryMemberNext :=
  parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows ×
    ReservedKeys × ReservedKeys × U32 × parse.artifact.manifest.Provenance × parse.artifact.decls.Group × Usize ×
    Array U8 32#usize × Usize × Usize × parse.artifact.decls.Group × Slice U8 × Slice U8

private abbrev DirectoryNameStep :=
  (parse.Input × parse.artifact.wire.Reader × ReservedKeys × U32) ⊕ DirectoryMemberStop

private abbrev DirectoryGeneratedNameResult :=
  (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader × ReservedKeys) ⊕
    (parse.Input × parse.artifact.wire.Reader × ReservedKeys × U32)

private noncomputable def directory_generated_name
    (prior : parse.artifact.decls.Directory) (input : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved children : ReservedKeys) (start index : Usize)
    (display : U32) : Result DirectoryNameStep := do
  let (readParent, tail) ← reader.u32
  let nameResult : DirectoryGeneratedNameResult ←
    match readParent with
    | .Ok word => do
      let parent ← lift (UScalar.cast .Usize word)
      if parent ≥ index then do
        let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr "kernel artifact name parent must precede its child")
        Result.ok (Sum.inl (.Err err, tail, children))
      else do
        let actualIndex ← lift (start.wrapping_add parent)
        let actualParent ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) rows.declarations actualIndex
        let displayIndex ← lift (start.wrapping_add parent)
        let displayParent ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) prior.display displayIndex
        let found ← input.env.name_key display
        let cloned ← env.NameKey.Insts.CoreCloneClone.clone found
        let named : (parse.artifact.wire.Reader × ReservedKeys) ⊕ (parse.Input × parse.artifact.wire.Reader × ReservedKeys × U32) ←
          match cloned with
          | .Str expectedParent suffix =>
            if expectedParent = displayParent then do
              let part ← lift (alloc.sync.Arc.deref suffix)
              let (key, env) ← input.env.str_name actualParent part
              Result.ok (Sum.inr ({ input with env }, tail, children, key))
            else Result.ok (Sum.inl (tail, children))
          | _ => Result.ok (Sum.inl (tail, children))
        match named with
        | .inl rejectedTail => do
          let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
            (toStr "kernel artifact generated name does not extend its parent")
          Result.ok (Sum.inl (.Err err, rejectedTail.1, rejectedTail.2))
        | .inr next => Result.ok (Sum.inr next)
    | .Err err => Result.ok (Sum.inl (.Err err, tail, children))
  match nameResult with
  | .inl stopped =>
    let (status, stoppedTail, seen) := stopped
    Result.ok (Sum.inr (status, prior.blocks, prior.arities, prior.display, prior.generated, input,
      stoppedTail, rows.declarations, reserved, seen))
  | .inr named => Result.ok (Sum.inl named)

private theorem directory_generated_name_fields
    {prior : parse.artifact.decls.Directory} {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved children : ReservedKeys} {start index : Usize}
    {display : U32} {step : DirectoryNameStep}
    (call : directory_generated_name prior input reader rows reserved children start index display = Result.ok step) :
    (∃ err tail, step = .inr (.Err err, prior.blocks, prior.arities, prior.display, prior.generated, input,
      tail, rows.declarations, reserved, children)) ∨
    ∃ word named tail key, step = .inl (named, tail, children, key) ∧ reader.u32 = Result.ok (.Ok word, tail) ∧
      DirectoryNameRead input prior.display.val rows.declarations.val start index.val display key (some word.val) named ∧
      DeclarationFrame input named ∧ named.t = input.t := by
  unfold directory_generated_name at call
  obtain ⟨⟨read, tail⟩, readAt, call⟩ := bind_eq_ok call
  cases read with
  | Err err =>
    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at call
    exact .inl ⟨err, tail, (Result.ok_injective call).symm⟩
  | Ok word =>
    simp only [Aeneas.Std.uncurry_apply_pair, lift, bind_ok] at call
    by_cases tooLate : UScalar.cast .Usize word ≥ index
    · simp only [tooLate, ↓reduceIte, Aeneas.Std.bind_assoc] at call
      obtain ⟨err, errorAt, call⟩ := bind_eq_ok call
      simp only [bind_ok] at call
      exact .inl ⟨err, tail, (Result.ok_injective call).symm⟩
    · simp only [tooLate, ↓reduceIte, Aeneas.Std.bind_assoc] at call
      obtain ⟨actualParent, actualAt, call⟩ := bind_eq_ok call
      obtain ⟨displayParent, displayAt, call⟩ := bind_eq_ok call
      obtain ⟨found, keyAt, call⟩ := bind_eq_ok call
      rw [nameKey_clone found, bind_ok] at call
      have reject {result : DirectoryNameStep}
          (run : (do
            let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "kernel artifact generated name does not extend its parent")
            Result.ok (.inr (.Err err, prior.blocks, prior.arities, prior.display, prior.generated, input,
              tail, rows.declarations, reserved, children))) = Result.ok result) :
          ∃ err, result = .inr (.Err err, prior.blocks, prior.arities, prior.display, prior.generated, input,
            tail, rows.declarations, reserved, children) := by
        obtain ⟨err, errorAt, resultAt⟩ := bind_eq_ok run
        exact ⟨err, (Result.ok_injective resultAt).symm⟩
      cases found with
      | Root =>
        simp only [bind_ok, Aeneas.Std.bind_assoc] at call
        obtain ⟨err, stopped⟩ := reject call
        exact .inl ⟨err, tail, stopped⟩
      | Num expectedParent value =>
        simp only [bind_ok, Aeneas.Std.bind_assoc] at call
        obtain ⟨err, stopped⟩ := reject call
        exact .inl ⟨err, tail, stopped⟩
      | Str expectedParent suffix =>
        by_cases same : expectedParent = displayParent
        · simp only [same, ↓reduceIte, Aeneas.Std.bind_assoc] at call
          obtain ⟨⟨key, env⟩, namedAt, call⟩ := bind_eq_ok call
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at call
          have nameRead := generatedNameBeforeMember namedAt keyAt same tooLate (indexGet displayAt) (indexGet actualAt)
          exact .inr ⟨word, { input with env }, tail, key, (Result.ok_injective call).symm, readAt, nameRead,
            .str namedAt (.suffix keyAt), rfl⟩
        · simp only [same, ↓reduceIte, bind_ok, Aeneas.Std.bind_assoc] at call
          obtain ⟨err, stopped⟩ := reject call
          exact .inl ⟨err, tail, stopped⟩

private noncomputable def directory_member_after_name
    (prior : parse.artifact.decls.Directory) (named : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved children : ReservedKeys) (block : U32)
    (provenance : parse.artifact.manifest.Provenance) (group : parse.artifact.decls.Group)
    (size : Usize) (address : Array U8 32#usize) (start index : Usize)
    (savedGroup : parse.artifact.decls.Group) (savedReader savedTail : Slice U8)
    (display key : U32) (generated : Bool) : Result (DirectoryMemberStop ⊕ DirectoryMemberNext) := do
  let relocated ← parse.artifact.decls.check_relocation named display key
  match relocated with
  | .Ok accepted =>
    let map ← env.Environment.impl.decls named.env
    let present ← storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord map key
    let placed : ReservedKeys ⊕ (DirectoryMemberNext ⊕ DirectoryMemberStop) ←
      if present then .ok (.inl reserved)
      else do
        let (fresh, nextReserved) ← std.collections.hash.set.HashSet.insert
          core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          reserved key
        if fresh then do
          let decls ← rows.declarations.push key
          let displays ← prior.display.push display
          let generatedFlags ← prior.generated.push generated
          let blocks ← prior.blocks.push block
          let (readArity, tail) ← reader.u32
          match readArity with
          | .Ok word =>
            let arity ← lift (UScalar.cast .Usize word)
            let arities ← prior.arities.push arity
            let readIndex ← parse.artifact.wire.index32 index
            match readIndex with
            | .Ok member =>
              let addresses ← prior.addresses.push (address, member)
              let nextIndex ← lift (index.wrapping_add 1#usize)
              .ok (.inr (.inl ({ prior with
                blocks := blocks
                arities := arities
                addresses := addresses
                display := displays
                generated := generatedFlags }, named, tail, { rows with declarations := decls },
                nextReserved, children, block, provenance, group, size, address, start, nextIndex,
                savedGroup, savedReader, savedTail)))
            | .Err err =>
              .ok (.inr (.inr (.Err err, blocks, arities, displays, generatedFlags,
                named, tail, decls, nextReserved, children)))
          | .Err err =>
            .ok (.inr (.inr (.Err err, blocks, prior.arities, displays, generatedFlags,
              named, tail, decls, nextReserved, children)))
        else .ok (.inl nextReserved)
    match placed with
    | .inl nextReserved =>
      let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr "duplicate kernel artifact declaration")
      .ok (.inl (.Err err, prior.blocks, prior.arities, prior.display, prior.generated,
        named, reader, rows.declarations, nextReserved, children))
    | .inr placed =>
      match placed with
      | .inl next => .ok (.inr next)
      | .inr stopped => .ok (.inl stopped)
  | .Err _ =>
    .ok (.inl (relocated, prior.blocks, prior.arities, prior.display, prior.generated,
      named, reader, rows.declarations, reserved, children))

private theorem directory_member_after_name_fields
    {prior : parse.artifact.decls.Directory} {named : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved children : ReservedKeys} {block display key : U32}
    {provenance : parse.artifact.manifest.Provenance} {group savedGroup : parse.artifact.decls.Group}
    {size start index : Usize} {address}
    {savedReader savedTail : Slice U8} {generated : Bool} {step : DirectoryMemberStop ⊕ DirectoryMemberNext}
    (call : directory_member_after_name prior named reader rows reserved children block provenance group size address
      start index savedGroup savedReader savedTail display key generated = Result.ok step) :
    (∃ err blocks arities displays flags tail decls finalReserved,
      step = .inl (.Err err, blocks, arities, displays, flags, named, tail, decls, finalReserved)) ∨
    ∃ (word member : U32) (tail : parse.artifact.wire.Reader) (nextReserved : ReservedKeys)
      (decls displays blocks : alloc.vec.Vec U32) (flags : alloc.vec.Vec Bool)
      (arities : alloc.vec.Vec Usize) (addresses : alloc.vec.Vec (_ × U32)),
      step = .inr ({ prior with
        blocks := blocks
        arities := arities
        addresses := addresses
        display := displays
        generated := flags }, named, tail, { rows with declarations := decls },
        nextReserved, children, block, provenance, group, size, address, start, index.wrapping_add 1#usize,
        savedGroup, savedReader, savedTail) ∧
      parse.artifact.decls.check_relocation named display key = Result.ok (.Ok ()) ∧
      Leap.EndStatement.lookupDeclInMap named.env.decls key = Result.ok none ∧
      DirectoryKeysAdded reserved nextReserved ([key]) ∧ DirectoryKeysExact reserved nextReserved ([key]) ∧
      reader.u32 = Result.ok (.Ok word, tail) ∧ parse.artifact.wire.index32 index = Result.ok (.Ok member) ∧
      decls.val = rows.declarations.val ++ [key] ∧ displays.val = prior.display.val ++ [display] ∧
      flags.val = prior.generated.val ++ [generated] ∧ blocks.val = prior.blocks.val ++ [block] ∧
      arities.val = prior.arities.val ++ [UScalar.cast .Usize word] ∧
      addresses.val = prior.addresses.val ++ [(address, member)] := by
  unfold directory_member_after_name at call
  obtain ⟨status, relocated, call⟩ := bind_eq_ok call
  cases status with
  | Err err =>
    exact .inl ⟨err, _, _, _, _, _, _, _, (Result.ok_injective call).symm⟩
  | Ok accepted =>
    have relocatedOK : parse.artifact.decls.check_relocation named display key = Result.ok (.Ok ()) :=
      (Subsingleton.elim accepted ()) ▸ relocated
    obtain ⟨map, mapAt, call⟩ := bind_eq_ok call
    obtain ⟨present, presentAt, call⟩ := bind_eq_ok call
    cases present with
    | true =>
      simp only [↓reduceIte, bind_ok] at call
      obtain ⟨err, errorAt, call⟩ := bind_eq_ok call
      exact .inl ⟨err, _, _, _, _, _, _, _, (Result.ok_injective call).symm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc] at call
      obtain ⟨⟨fresh, nextReserved⟩, inserted, call⟩ := bind_eq_ok call
      cases fresh with
      | false =>
        simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok] at call
        obtain ⟨err, errorAt, call⟩ := bind_eq_ok call
        exact .inl ⟨err, _, _, _, _, _, _, _, (Result.ok_injective call).symm⟩
      | true =>
        simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte, Aeneas.Std.bind_assoc] at call
        obtain ⟨decls, declAt, call⟩ := bind_eq_ok call
        obtain ⟨displays, displayAt, call⟩ := bind_eq_ok call
        obtain ⟨flags, flagAt, call⟩ := bind_eq_ok call
        obtain ⟨blocks, blockAt, call⟩ := bind_eq_ok call
        obtain ⟨⟨arity, tail⟩, arityAt, call⟩ := bind_eq_ok call
        cases arity with
        | Err err =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at call
          exact .inl ⟨err, _, _, _, _, _, _, _, (Result.ok_injective call).symm⟩
        | Ok word =>
          simp only [Aeneas.Std.uncurry_apply_pair, lift, bind_ok, Aeneas.Std.bind_assoc] at call
          obtain ⟨arities, aritiesAt, call⟩ := bind_eq_ok call
          obtain ⟨readIndex, indexAt, call⟩ := bind_eq_ok call
          cases readIndex with
          | Err err =>
            simp only [bind_ok] at call
            exact .inl ⟨err, _, _, _, _, _, _, _, (Result.ok_injective call).symm⟩
          | Ok member =>
            simp only [bind_ok, Aeneas.Std.bind_assoc] at call
            obtain ⟨addresses, addressAt, call⟩ := bind_eq_ok call
            obtain ⟨added, exactKeys⟩ := directory_reservation_fields inserted
            exact .inr ⟨word, member, tail, nextReserved, decls, displays, blocks, flags, arities, addresses,
              (Result.ok_injective call).symm, relocatedOK, directory_key_absent mapAt presentAt, added,
              exactKeys, arityAt, indexAt, vec_push_val declAt, vec_push_val displayAt, vec_push_val flagAt,
              vec_push_val blockAt, vec_push_val aritiesAt, vec_push_val addressAt⟩

private def finishDirectoryMember (prior : parse.artifact.decls.Directory) (rows : parse.artifact.arena.Rows)
    (recurse : DirectoryMemberNext → Result DirectoryLoopReturn) :
    DirectoryMemberStop ⊕ DirectoryMemberNext → Result DirectoryLoopReturn
  | .inl stopped =>
    let (status, blocks, arities, display, generated, input, reader, decls, reserved) := stopped
    .ok (.inl (status, { prior with
      blocks := blocks
      arities := arities
      display := display
      generated := generated }, input, reader, { rows with declarations := decls }, reserved))
  | .inr next => recurse next

private def directory_next_placement (imported : Slice parse.artifact.InstalledRows) :
    DirectoryMemberNext → DirectoryLoopReturn → Prop
  | (directory, input, reader, rows, reserved, _, block, _, _, size, address, start, index, _, _, _) =>
    directoryMemberResult imported input reader directory rows reserved block address start index.val
      (size.val - index.val)

private def directory_next_remaining : DirectoryMemberNext → Nat
  | (_, _, _, _, _, _, _, _, _, size, _, _, index, _, _, _) => size.val - index.val

private theorem directory_members_cons {imported : Slice parse.artifact.InstalledRows}
    {input named final : parse.Input} {reader nextReader tail : parse.artifact.wire.Reader}
    {prior directory : parse.artifact.decls.Directory} {rows installed : parse.artifact.arena.Rows}
    {reserved nextReserved finalReserved finalChildren : ReservedKeys} {block : U32}
    {address : Array U8 32#usize} {start : Usize} {first count : Nat}
    {member : DirectoryMemberRead} {decls displays blocks : alloc.vec.Vec U32}
    {generated : alloc.vec.Vec Bool} {arities : alloc.vec.Vec Usize}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (wireRead : reads readDirMember (remainingBytes reader) member.wire (remainingBytes nextReader))
    (indexAt : member.member.val = first) (digestAt : member.digest = address)
    (fieldsAt : DirectoryMemberFields rows imported member)
    (declAt : decls.val = rows.declarations.val ++ [member.key])
    (displayAt : displays.val = prior.display.val ++ [member.display])
    (generatedAt : generated.val = prior.generated.val ++ [member.generated])
    (arityAt : arities.val = prior.arities.val ++ [member.arity])
    (blockAt : blocks.val = prior.blocks.val ++ [block])
    (addressAt : addresses.val = prior.addresses.val ++ [(member.digest, member.member)])
    (fresh : DirectoryKeysAdded reserved nextReserved ([member.key]))
    (exactKeys : DirectoryKeysExact reserved nextReserved ([member.key]))
    (frame : DirectoryReserveFrame input named rows { rows with declarations := decls } ([member.key]))
    (nonzero : member.display ≠ 0#u32)
    (noCopy : parse.views.Input.artifact_has_copy_component input member.display = Result.ok false)
    (nameAt : DirectoryNameRead input prior.display.val rows.declarations.val start first
      member.display member.key member.wire.parent named)
    (relocated : parse.artifact.decls.check_relocation named member.display member.key = Result.ok (.Ok ()))
    (rest : directoryMemberResult imported named nextReader
      { prior with
        display := displays
        generated := generated
        arities := arities
        blocks := blocks
        addresses := addresses }
      { rows with declarations := decls } nextReserved block address start (first + 1) count
      (.inr (directory, final, tail, installed, finalReserved, finalChildren))) :
    directoryMemberResult imported input reader prior rows reserved block address start first (count + 1)
      (.inr (directory, final, tail, installed, finalReserved, finalChildren)) := by
  obtain ⟨members, placed, len, readRest, indices, digests, declarations, finalDisplay, finalGenerated,
    finalArities, finalBlocks, finalAddresses, groups, sizes, wire, finalFresh, fields, namesKept,
    tailFrame, finalExact, steps⟩ := rest
  refine ⟨member.wire :: members, member :: placed, by simp only [List.length_cons, len],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, groups, sizes, by simp only [List.map_cons, wire],
    fresh.cons finalFresh, ?_, namesKept, DirectoryReserveFrame.append frame tailFrame,
    exactKeys.cons finalExact, ?_⟩
  · simp only [reads] at wireRead readRest
    simp [reads, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, wireRead, readRest]
  · simp only [List.map_cons, indexAt, indices, List.range'_succ]
  · intro other contains
    rcases List.mem_cons.mp contains with rfl | old
    · exact digestAt
    · exact digests other old
  · rw [declarations, declAt, List.map_cons, List.append_assoc, List.singleton_append]
  · rw [finalDisplay, displayAt, List.map_cons, List.append_assoc, List.singleton_append]
  · rw [finalGenerated, generatedAt, List.map_cons, List.append_assoc, List.singleton_append]
  · rw [finalArities, arityAt, List.map_cons, List.append_assoc, List.singleton_append]
  · rw [finalBlocks, blockAt, List.map_cons, List.append_assoc, List.singleton_append]
  · rw [finalAddresses, addressAt, List.map_cons, List.append_assoc, List.singleton_append]
  · intro other contains
    rcases List.mem_cons.mp contains with rfl | old
    · exact fieldsAt
    · exact DirectoryMemberFields.declarations.mp (fields other old)
  · apply DirectoryPlacementSteps.cons nonzero noCopy nameAt relocated
    simpa only [displayAt, declAt] using steps

private theorem directory_member_read_tail
    {imported : Slice parse.artifact.InstalledRows} {input named : parse.Input}
    {prior : parse.artifact.decls.Directory} {rows : parse.artifact.arena.Rows} {reserved children : ReservedKeys}
    {reader afterDisplay beforeArity : parse.artifact.wire.Reader} {displayRef : parse.artifact.wire.Row}
    {parent : Option Nat} {block display key : U32}
    {provenance : parse.artifact.manifest.Provenance} {group savedGroup : parse.artifact.decls.Group}
    {size start index : Usize} {address : Array U8 32#usize}
    {savedReader savedTail : Slice U8} {generated : Bool} {returned : DirectoryLoopReturn}
    {recurse : DirectoryMemberNext → Result DirectoryLoopReturn}
    (more : index < size)
    (readDisplay : reader.row = Result.ok (.Ok displayRef, afterDisplay))
    (resolved : parse.artifact.arena.resolve displayRef rows imported .Names = Result.ok (.Ok display))
    (readParent : DirectoryParentFields afterDisplay parent beforeArity)
    (generatedAt : parent.isSome = generated)
    (nonzero : display ≠ 0#u32)
    (noCopy : parse.views.Input.artifact_has_copy_component input display = Result.ok false)
    (nameAt : DirectoryNameRead input prior.display.val rows.declarations.val start index.val display key
      parent named)
    (nameFrame : DeclarationFrame input named) (termFrame : named.t = input.t)
    (recurseOK : ∀ next out, recurse next = Result.ok out →
      directory_next_remaining next < size.val - index.val → directory_next_placement imported next out)
    (call : (Aeneas.Std.bind (directory_member_after_name prior named beforeArity rows reserved children block provenance group size
      address start index savedGroup savedReader savedTail display key generated) (finishDirectoryMember prior rows recurse)) =
      Result.ok returned) :
    directoryMemberResult imported input reader prior rows reserved block address start index.val
      (size.val - index.val) returned := by
  obtain ⟨step, stepAt, call⟩ := bind_eq_ok call
  have displayFound : DirectoryDisplayRead rows.names imported display := ⟨displayRef, rows, rfl, resolved⟩
  rcases directory_member_after_name_fields stepAt with
    ⟨err, blocks, arities, displays, flags, tail, decls, finalReserved, rfl⟩ |
    ⟨word, member, suffix, nextReserved, decls, displays, blocks, flags, arities, addresses, rfl,
      relocated, vacantAt, fresh, exactKeys, arityAt, indexAt, declAt, displayAt, flagAt, blockAt,
      aritiesAt, addressAt⟩
  · cases Result.ok_injective call
    exact .last displayFound nameAt
  · have advanced : (index.wrapping_add 1#usize).val = index.val + 1 :=
      usize_wrapping_succ_val index more (by scalar_tac)
    have shorter : size.val - (index.wrapping_add 1#usize).val < size.val - index.val := by
      have bound : index.val < size.val := more
      omega
    simp only [finishDirectoryMember] at call
    have observed := recurseOK _ _ call shorter
    dsimp only [directory_next_placement] at observed
    rw [advanced] at observed
    cases returned with
    | inl stopped =>
      rcases stopped with ⟨status, rejectedDirectory, out, tail, rejectedRows, rejectedKeys⟩
      cases status with
      | Ok accepted => exact observed.elim
      | Err err =>
        refine .cons displayFound nameAt ?_
        simpa only [directoryMemberResult, displayAt, declAt] using observed
    | inr completed =>
      rcases completed with ⟨directory, out, tail, installed, finalReserved, finalChildren⟩
      let head : DirectoryMemberRead :=
        ⟨key, display, generated, UScalar.cast .Usize word, address, member,
          ⟨wireRow displayRef, parent, word.val⟩⟩
      have wordValue : (UScalar.cast .Usize word).val = word.val := by scalar_tac
      have headFields : DirectoryMemberFields rows imported head :=
        ⟨generatedAt, wordValue.symm, displayRef, rfl, resolved⟩
      have headFrame : DirectoryReserveFrame input named rows { rows with declarations := decls } ([head.key]) := by
        refine ⟨⟨nameFrame, ?_⟩, termFrame, rfl, rfl, rfl, rfl⟩
        simpa only [List.mem_singleton, forall_eq, head, nameFrame.1.1] using vacantAt
      have remaining : size.val - index.val = (size.val - (index.val + 1)) + 1 := by
        have bound : index.val < size.val := more
        omega
      rw [remaining]
      exact directory_members_cons (member := head) (directory_member_fields readDisplay readParent arityAt)
        (index32_value indexAt) rfl headFields declAt displayAt flagAt aritiesAt blockAt addressAt fresh exactKeys
        headFrame nonzero noCopy nameAt relocated observed

private noncomputable def directory_member_with_name
    (prior : parse.artifact.decls.Directory) (input : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved children : ReservedKeys) (block : U32)
    (provenance : parse.artifact.manifest.Provenance) (group : parse.artifact.decls.Group)
    (size : Usize) (address : Array U8 32#usize) (start index : Usize)
    (savedGroup : parse.artifact.decls.Group) (savedReader savedTail : Slice U8)
    (display : U32) (generated : Bool) : Result (DirectoryMemberStop ⊕ DirectoryMemberNext) := do
  let nameStep : DirectoryNameStep ←
    if generated then directory_generated_name prior input reader rows reserved children start index display
    else do
      let (key, named) ← parse.views.Input.replay_declaration_name input display
      .ok (.inl (named, reader, children, key))
  let step : DirectoryMemberStop ⊕ DirectoryMemberNext ←
    match nameStep with
    | .inl named =>
      let (named, tail, children, key) := named
      directory_member_after_name prior named tail rows reserved children block provenance group size address
        start index savedGroup savedReader savedTail display key generated
    | .inr stopped => .ok (.inl stopped)
  match step with
  | .inl _ => .ok step
  | .inr _ => .ok step

private theorem directory_member_name_exit {step : DirectoryMemberStop ⊕ DirectoryMemberNext}
    {prior : parse.artifact.decls.Directory} {rows : parse.artifact.arena.Rows}
    {recurse : DirectoryMemberNext → Result DirectoryLoopReturn} :
    (do
      let next ← (match step with | .inl _ => Result.ok step | .inr _ => Result.ok step)
      finishDirectoryMember prior rows recurse next) = finishDirectoryMember prior rows recurse step := by
  cases step <;> simp only [bind_ok]

private theorem directory_member_with_name_read
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {prior : parse.artifact.decls.Directory} {rows : parse.artifact.arena.Rows} {reserved children : ReservedKeys}
    {reader afterDisplay afterFlag : parse.artifact.wire.Reader} {displayRef : parse.artifact.wire.Row}
    {block display : U32} {provenance : parse.artifact.manifest.Provenance}
    {group savedGroup : parse.artifact.decls.Group} {size start index : Usize} {address : Array U8 32#usize}
    {savedReader savedTail : Slice U8} {generated : Bool} {returned : DirectoryLoopReturn}
    {recurse : DirectoryMemberNext → Result DirectoryLoopReturn}
    (more : index < size)
    (readDisplay : reader.row = Result.ok (.Ok displayRef, afterDisplay))
    (resolved : parse.artifact.arena.resolve displayRef rows imported .Names = Result.ok (.Ok display))
    (readFlag : afterDisplay.flag = Result.ok (.Ok generated, afterFlag))
    (nonzero : display ≠ 0#u32)
    (noCopy : parse.views.Input.artifact_has_copy_component input display = Result.ok false)
    (recurseOK : ∀ next out, recurse next = Result.ok out →
      directory_next_remaining next < size.val - index.val → directory_next_placement imported next out)
    (call : (Aeneas.Std.bind (directory_member_with_name prior input afterFlag rows reserved children block provenance group size
      address start index savedGroup savedReader savedTail display generated) (finishDirectoryMember prior rows recurse)) =
      Result.ok returned) :
    directoryMemberResult imported input reader prior rows reserved block address start index.val
      (size.val - index.val) returned := by
  unfold directory_member_with_name at call
  simp only [Aeneas.Std.bind_assoc] at call
  cases generated with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc] at call
    obtain ⟨⟨key, named⟩, replayed, call⟩ := bind_eq_ok call
    obtain ⟨frame, terms⟩ := view_declaration_name_frame replayed
    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, directory_member_name_exit] at call
    exact directory_member_read_tail more readDisplay resolved (.none readFlag) rfl nonzero noCopy
      (.replay replayed) frame terms recurseOK call
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨step, nameAt, call⟩ := bind_eq_ok call
    rcases directory_generated_name_fields nameAt with
      ⟨err, tail, rfl⟩ | ⟨word, named, tail, key, rfl, readWord, nameRead, frame, terms⟩
    · simp only [bind_ok, finishDirectoryMember] at call
      cases Result.ok_injective call
      exact .nil
    · simp only [directory_member_name_exit] at call
      exact directory_member_read_tail more readDisplay resolved (.some readFlag readWord) rfl nonzero noCopy
        nameRead frame terms recurseOK call

private abbrev DirectoryDisplayStep :=
  parse.artifact.wire.Reader ⊕ (DirectoryMemberNext ⊕ DirectoryMemberStop)

private noncomputable def directory_member_display
    (prior : parse.artifact.decls.Directory) (input : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved children : ReservedKeys) (block : U32)
    (provenance : parse.artifact.manifest.Provenance) (group : parse.artifact.decls.Group)
    (size : Usize) (address : Array U8 32#usize) (start index : Usize)
    (savedGroup : parse.artifact.decls.Group) (savedReader savedTail : Slice U8)
    (display : U32) : Result DirectoryDisplayStep := do
  if display = 0#u32 then .ok (.inl reader)
  else
    let hasCopy ← parse.views.Input.artifact_has_copy_component input display
    if hasCopy then .ok (.inl reader)
    else
      let names ← env.Environment.impl.names input.env
      let length ← verified_arena.Arena.len names
      let checkedLength ← parse.artifact.wire.index32 length
      match checkedLength with
      | .Ok _ =>
        let nested ← env.Environment.has_root input.env display (toStr "_nested")
        if nested then
          let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
            (toStr "invalid kernel artifact display name with reserved prefix '_nested'")
          .ok (.inr (.inr (.Err err, prior.blocks, prior.arities, prior.display, prior.generated, input,
            reader, rows.declarations, reserved, children)))
        else
          let (flag, tail) ← reader.flag
          let step : DirectoryMemberStop ⊕ DirectoryMemberNext ←
            match flag with
            | .Ok generated =>
              let (checked, nextChildren) ← parse.artifact.decls.check_child_display input children display generated
              match checked with
              | .Ok _ =>
                directory_member_with_name prior input tail rows reserved nextChildren block provenance group size address
                  start index savedGroup savedReader savedTail display generated
              | .Err _ =>
                .ok (.inl (checked, prior.blocks, prior.arities, prior.display, prior.generated, input,
                  tail, rows.declarations, reserved, nextChildren))
            | .Err err =>
              .ok (.inl (.Err err, prior.blocks, prior.arities, prior.display, prior.generated, input,
                tail, rows.declarations, reserved, children))
          match step with
          | .inl stopped => .ok (.inr (.inr stopped))
          | .inr next => .ok (.inr (.inl next))
      | .Err err =>
        .ok (.inr (.inr (.Err err, prior.blocks, prior.arities, prior.display, prior.generated, input,
          reader, rows.declarations, reserved, children)))

private abbrev DirectoryPrefixStep :=
  (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader) ⊕
    (DirectoryMemberNext ⊕ DirectoryMemberStop)

private noncomputable def directory_display_to_prefix (prior : parse.artifact.decls.Directory)
    (input : parse.Input) (rows : parse.artifact.arena.Rows) (reserved children : ReservedKeys) :
    DirectoryDisplayStep → Result DirectoryPrefixStep
  | .inl tail => do
    let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
      (toStr "invalid kernel artifact display name")
    .ok (.inr (.inr (.Err err, prior.blocks, prior.arities, prior.display, prior.generated, input,
      tail, rows.declarations, reserved, children)))
  | .inr step => .ok (.inr step)

private def finishDirectoryPrefix
    (prior : parse.artifact.decls.Directory) (input : parse.Input)
    (rows : parse.artifact.arena.Rows) (reserved children : ReservedKeys)
    (recurse : DirectoryMemberNext → Result DirectoryLoopReturn) (step : DirectoryPrefixStep) :
    Result DirectoryLoopReturn := do
  let after : DirectoryMemberStop ⊕ DirectoryMemberNext ←
    match step with
    | .inl stopped =>
      let (status, tail) := stopped
      .ok (.inl (status, prior.blocks, prior.arities, prior.display, prior.generated, input, tail,
        rows.declarations, reserved, children))
    | .inr checked =>
      match checked with
      | .inl next => .ok (.inr next)
      | .inr stopped => .ok (.inl stopped)
  finishDirectoryMember prior rows recurse after

private noncomputable def finishDirectoryDisplay
    (prior : parse.artifact.decls.Directory) (input : parse.Input)
    (rows : parse.artifact.arena.Rows) (reserved children : ReservedKeys)
    (recurse : DirectoryMemberNext → Result DirectoryLoopReturn) (step : DirectoryDisplayStep) :
    Result DirectoryLoopReturn := do
  let checked ← directory_display_to_prefix prior input rows reserved children step
  finishDirectoryPrefix prior input rows reserved children recurse checked

private theorem directory_display_step_exit
    {prior : parse.artifact.decls.Directory} {input : parse.Input}
    {rows : parse.artifact.arena.Rows} {reserved children : ReservedKeys}
    {recurse : DirectoryMemberNext → Result DirectoryLoopReturn} (step : DirectoryMemberStop ⊕ DirectoryMemberNext) :
    (do
      let after ← (match step with
        | .inl stopped => Result.ok (.inr (.inr stopped))
        | .inr next => Result.ok (.inr (.inl next)))
      finishDirectoryDisplay prior input rows reserved children recurse after) = finishDirectoryMember prior rows recurse step := by
  cases step <;> simp only [bind_ok, finishDirectoryDisplay, directory_display_to_prefix, finishDirectoryPrefix]

private theorem directory_display_rejected
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {prior : parse.artifact.decls.Directory} {rows : parse.artifact.arena.Rows} {reserved children : ReservedKeys}
    {reader tail : parse.artifact.wire.Reader} {block : U32} {address : Array U8 32#usize}
    {start : Usize} {index count : Nat} {returned : DirectoryLoopReturn}
    {recurse : DirectoryMemberNext → Result DirectoryLoopReturn}
    (call : finishDirectoryDisplay prior input rows reserved children recurse (.inl tail) = Result.ok returned) :
    directoryMemberResult imported input reader prior rows reserved block address start index count returned := by
  unfold finishDirectoryDisplay directory_display_to_prefix at call
  simp only [Aeneas.Std.bind_assoc] at call
  obtain ⟨err, errAt, call⟩ := bind_eq_ok call
  simp only [bind_ok, finishDirectoryPrefix, finishDirectoryMember] at call
  change Result.ok (.inl (.Err err, prior, input, tail, rows, reserved, children)) = Result.ok returned at call
  cases Result.ok_injective call
  exact .nil

private theorem directory_member_display_read
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {prior : parse.artifact.decls.Directory} {rows : parse.artifact.arena.Rows} {reserved children : ReservedKeys}
    {reader afterDisplay : parse.artifact.wire.Reader} {displayRef : parse.artifact.wire.Row}
    {block display : U32} {provenance : parse.artifact.manifest.Provenance}
    {group savedGroup : parse.artifact.decls.Group} {size start index : Usize} {address : Array U8 32#usize}
    {savedReader savedTail : Slice U8} {returned : DirectoryLoopReturn}
    {recurse : DirectoryMemberNext → Result DirectoryLoopReturn}
    (more : index < size)
    (readDisplay : reader.row = Result.ok (.Ok displayRef, afterDisplay))
    (resolved : parse.artifact.arena.resolve displayRef rows imported .Names = Result.ok (.Ok display))
    (recurseOK : ∀ next out, recurse next = Result.ok out →
      directory_next_remaining next < size.val - index.val → directory_next_placement imported next out)
    (call : (Aeneas.Std.bind (directory_member_display prior input afterDisplay rows reserved children block provenance group size
      address start index savedGroup savedReader savedTail display)
      (finishDirectoryDisplay prior input rows reserved children recurse)) =
      Result.ok returned) :
    directoryMemberResult imported input reader prior rows reserved block address start index.val
      (size.val - index.val) returned := by
  unfold directory_member_display at call
  by_cases zero : display = 0#u32
  · rw [ite_eq_left zero, bind_ok] at call
    exact directory_display_rejected call
  · rw [ite_eq_right zero] at call
    simp only [Aeneas.Std.bind_assoc] at call
    obtain ⟨hasCopy, copyAt, call⟩ := bind_eq_ok call
    cases hasCopy with
    | true =>
      simp only [↓reduceIte, bind_ok] at call
      exact directory_display_rejected call
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc] at call
      obtain ⟨names, namesAt, call⟩ := bind_eq_ok call
      obtain ⟨length, lenAt, call⟩ := bind_eq_ok call
      obtain ⟨status, checkedAt, call⟩ := bind_eq_ok call
      cases status with
      | Err err =>
        simp only [bind_ok, finishDirectoryDisplay, directory_display_to_prefix, finishDirectoryPrefix,
          finishDirectoryMember] at call
        cases Result.ok_injective call
        exact .nil
      | Ok checked =>
        simp only [Aeneas.Std.bind_assoc] at call
        obtain ⟨nested, _, call⟩ := bind_eq_ok call
        cases nested with
        | true =>
          simp only [↓reduceIte, Aeneas.Std.bind_assoc] at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          simp only [bind_ok, finishDirectoryDisplay, directory_display_to_prefix, finishDirectoryPrefix,
            finishDirectoryMember] at call
          cases Result.ok_injective call
          exact .nil
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc] at call
          obtain ⟨⟨flag, afterFlag⟩, flagAt, call⟩ := bind_eq_ok call
          cases flag with
          | Err err =>
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, finishDirectoryDisplay,
              directory_display_to_prefix, finishDirectoryPrefix, finishDirectoryMember] at call
            cases Result.ok_injective call
            exact .nil
          | Ok generated =>
            simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_assoc] at call
            obtain ⟨⟨checkedChild, nextChildren⟩, _, call⟩ := bind_eq_ok call
            cases checkedChild with
            | Err _ =>
              simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, finishDirectoryDisplay,
                directory_display_to_prefix, finishDirectoryPrefix, finishDirectoryMember] at call
              cases Result.ok_injective call
              exact .nil
            | Ok _ =>
              simp only [Aeneas.Std.uncurry_apply_pair, directory_display_step_exit] at call
              exact directory_member_with_name_read more readDisplay resolved flagAt zero copyAt recurseOK call

private theorem directory_members_done
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {prior : parse.artifact.decls.Directory} {rows : parse.artifact.arena.Rows} {reserved children : ReservedKeys}
    {reader : parse.artifact.wire.Reader} {block : U32}
    {start index size : Usize} {address : Array U8 32#usize}
    (done : ¬ index < size) :
    directoryMemberResult imported input reader prior rows reserved block address start index.val
      (size.val - index.val) (.inr (prior, input, reader, rows, reserved, children)) := by
  have bound : size.val ≤ index.val := Nat.le_of_not_gt done
  rw [Nat.sub_eq_zero_of_le bound]
  refine ⟨[], [], rfl, rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp, rfl, rfl, rfl,
    ⟨⟨by simp, by simp⟩, by simp, fun key unchanged => unchanged⟩, List.forall_mem_nil _, rfl,
    ⟨⟨DeclarationFrame.refl _, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩, by simp [DirectoryKeysExact], .nil⟩

private theorem directory_members_read (imported : Slice parse.artifact.InstalledRows) :
    ∀ directory input reader rows reserved children block provenance group size address start index g s s1 returned,
      parse.artifact.decls.Directory.read_block_loop imported directory input reader rows reserved children
        block provenance group size address start index g s s1 = Result.ok returned →
      directoryMemberResult imported input reader directory rows reserved block address start index.val
        (size.val - index.val) returned := by
  intro directory input reader rows reserved children block provenance group size address start index g s s1 returned
  generalize measured : size.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing directory input reader rows reserved children block
      provenance group size address start index g s s1 returned with
  | ind remaining ih =>
    intro call
    rw [parse.artifact.decls.Directory.read_block_loop] at call
    by_cases more : index < size
    · rw [ite_eq_left more] at call
      let recurse := fun next : DirectoryMemberNext =>
        let (directory, input, reader, rows, reserved, children, block, provenance, group, size, address, start,
          index, g, s, s1) := next
        parse.artifact.decls.Directory.read_block_loop imported directory input reader rows reserved children
          block provenance group size address start index g s s1
      have recurseOK (next : DirectoryMemberNext) (out : DirectoryLoopReturn)
          (run : recurse next = Result.ok out)
          (shorter : directory_next_remaining next < size.val - index.val) :
          directory_next_placement imported next out := by
        rcases next with ⟨d, i, r, table, seen, used, b, p, k, n, a, base, current, tag, field, suffix⟩
        change directoryMemberResult imported i r d table seen b a base current.val (n.val - current.val) out
        change n.val - current.val < size.val - index.val at shorter
        exact ih _ (measured ▸ shorter) d i r table seen used b p k n a base current tag field suffix out rfl run
      obtain ⟨⟨row, tail⟩, rowAt, call⟩ := bind_eq_ok call
      rw [← measured]
      cases row with
      | Err err =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at call
        cases Result.ok_injective call
        exact .nil
      | Ok ref =>
        simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_assoc] at call
        obtain ⟨found, resolved, call⟩ := bind_eq_ok call
        cases found with
        | Err err =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at call
          cases Result.ok_injective call
          exact .nil
        | Ok display =>
          dsimp! only at call
          obtain ⟨prefixStep, prefixAt, finished⟩ := bind_eq_ok call
          obtain ⟨step, stepAt, checked⟩ := bind_eq_ok prefixAt
          have displayAt : directory_member_display directory input tail rows reserved children block provenance group size
              address start index g s s1 display = Result.ok step := stepAt
          have checkedAt : directory_display_to_prefix directory input rows reserved children step = Result.ok prefixStep := checked
          have finishedAt : finishDirectoryPrefix directory input rows reserved children recurse prefixStep = Result.ok returned :=
            finished
          apply directory_member_display_read more rowAt resolved recurseOK
          unfold finishDirectoryDisplay
          rw [displayAt, bind_ok, checkedAt, bind_ok]
          exact finishedAt
    · rw [ite_eq_right more] at call
      cases Result.ok_injective call
      rw [← measured]
      exact directory_members_done more

/-- The actual directory rows of one independently decoded block. -/
structure DirectoryBlockRead where
  ordinal : U32
  group : parse.artifact.decls.Group
  size : Usize
  digest : Digest
  members : List DirMember
  placed : List DirectoryMemberRead
  single : group = .Single → size.val = 1

def DirectoryBlockRead.record (b : DirectoryBlockRead) : DirBlock :=
  ⟨groupView b.group, b.digest, b.members⟩

/-- A successful directory block read records each member placement and the reservation changes. -/
theorem directory_block_placement_exact {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' children children' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved children block provenance =
      Result.ok (.Ok (), after, input', tail, rows', reserved', children')) :
    ∃ decoded : DirectoryBlockRead,
      reads (readDirBlock (provenanceView provenance)) (remainingBytes r)
        decoded.record (remainingBytes tail) ∧
      decoded.ordinal = block ∧ decoded.members.length = decoded.size.val ∧
      decoded.placed.map (fun p => p.member.val) = List.range' 0 decoded.size.val ∧
      (∀ p ∈ decoded.placed, p.digest.val.map (fun b => UInt8.ofNat b.val) = decoded.digest.toArray.toList) ∧
      rows'.declarations.val = rows.declarations.val ++ decoded.placed.map (·.key) ∧
      after.display.val = prior.display.val ++ decoded.placed.map (·.display) ∧
      after.generated.val = prior.generated.val ++ decoded.placed.map (·.generated) ∧
      after.arities.val = prior.arities.val ++ decoded.placed.map (·.arity) ∧
      after.blocks.val = prior.blocks.val ++ decoded.placed.map (fun _ => block) ∧
      after.addresses.val = prior.addresses.val ++ decoded.placed.map (fun p => (p.digest, p.member)) ∧
      after.groups.val = prior.groups.val ++ [decoded.group] ∧
      after.sizes.val = prior.sizes.val ++ [decoded.size] ∧
      decoded.placed.map (·.wire) = decoded.members ∧
      DirectoryKeysAdded reserved reserved' (decoded.placed.map (·.key)) ∧
      (∀ member ∈ decoded.placed, DirectoryMemberFields rows imported member) ∧ rows'.names = rows.names ∧
      DirectoryReserveFrame input input' rows rows' (decoded.placed.map (·.key)) ∧
      DirectoryKeysExact reserved reserved' (decoded.placed.map (·.key)) ∧
      DirectoryPlacementSteps (alloc.vec.Vec.len rows.declarations) input prior.display.val
        rows.declarations.val 0 decoded.placed input' := by
  obtain ⟨group, size, digest, wireAddress, addressBytes, rGroup, rCount, rDigest, groups, sizes, result,
    groupField, sizeField, positive, single, bootstrap, digestField, digestBytes, addressAt, groupsAt, sizesAt, loop, returned⟩ :=
    directory_block_header call
  have observed := directory_members_read imported { prior with groups := groups, sizes := sizes }
    input rDigest rows reserved children block provenance group size wireAddress (alloc.vec.Vec.len rows.declarations)
    0#usize .Single rGroup.remaining rCount.remaining result loop
  cases result with
  | inl stopped =>
    obtain ⟨status, _, _, _, _, _⟩ := stopped
    cases status with
    | Err _ => cases Result.ok_injective returned
    | Ok _ => exact observed.elim
  | inr completed =>
    rcases completed with ⟨directory, out, cursor, table, seen, used⟩
    cases Result.ok_injective returned
    obtain ⟨members, placed, count, rest, indices, hashes, decls, displays, generated,
      arities, blocks, addresses, groupsKept, sizesKept, wire, fresh, fields, namesKept, frame, exactKeys, steps⟩ := observed
    have lengthEq : members.length = size.val := by simpa using count
    have wireDigest : digest.toArray.toList =
        wireAddress.val.map (fun b => UInt8.ofNat b.val) := by
      unfold core.array.TryFromArrayCopySlice.try_from at addressAt
      split at addressAt
      · cases core.result.Result.Ok.inj (Result.ok_injective addressAt)
        simpa using congrArg Array.toList digestBytes
      · cases Result.ok_injective addressAt
    have singleGuard : groupView group = .single → size.val = 1 := by
      intro h
      cases group <;> first | exact single rfl | cases h
    have bootstrapGuard : groupView group = .bootstrapInductive →
        provenanceView provenance = .stockBootstrap := by
      intro h
      have tag : group = .BootstrapInductive := by cases group <;> first | rfl | cases h
      rw [bootstrap tag]
      rfl
    change reads (readMany (size.val - (0#usize).val) readDirMember)
      (remainingBytes rDigest) members (remainingBytes tail) at rest
    have zero : (0#usize).val = 0 := rfl
    simp only [reads, zero, Nat.sub_zero] at rest
    simp only [reads] at groupField sizeField digestField
    refine ⟨⟨block, group, size, digest, members, placed, single⟩, ?_, rfl, lengthEq, ?_, ?_, decls, displays, generated,
      arities, blocks, addresses, ?_, ?_, wire, fresh, fields, namesKept, frame, exactKeys, steps⟩
    · simp [reads, readDirBlock, Bind.bind, StateT.bind, Pure.pure, StateT.pure, groupField, sizeField,
        guard, positive, ite_eq_left singleGuard, ite_eq_left bootstrapGuard, digestField, rest, DirectoryBlockRead.record]
    · simpa only [zero, Nat.sub_zero] using indices
    · intro p present
      rw [hashes p present, wireDigest]
    · exact groupsKept.trans groupsAt
    · exact sizesKept.trans sizesAt

theorem directory_block_placement {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' children children' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved children block provenance =
      Result.ok (.Ok (), after, input', tail, rows', reserved', children')) :
    ∃ decoded : DirectoryBlockRead,
      reads (readDirBlock (provenanceView provenance)) (remainingBytes r)
        decoded.record (remainingBytes tail) ∧
      decoded.ordinal = block ∧ decoded.members.length = decoded.size.val ∧
      decoded.placed.map (fun p => p.member.val) = List.range' 0 decoded.size.val ∧
      (∀ p ∈ decoded.placed, p.digest.val.map (fun b => UInt8.ofNat b.val) = decoded.digest.toArray.toList) ∧
      rows'.declarations.val = rows.declarations.val ++ decoded.placed.map (·.key) ∧
      after.display.val = prior.display.val ++ decoded.placed.map (·.display) ∧
      after.generated.val = prior.generated.val ++ decoded.placed.map (·.generated) ∧
      after.arities.val = prior.arities.val ++ decoded.placed.map (·.arity) ∧
      after.blocks.val = prior.blocks.val ++ decoded.placed.map (fun _ => block) ∧
      after.addresses.val = prior.addresses.val ++ decoded.placed.map (fun p => (p.digest, p.member)) ∧
      after.groups.val = prior.groups.val ++ [decoded.group] ∧
      after.sizes.val = prior.sizes.val ++ [decoded.size] ∧
      decoded.placed.map (·.wire) = decoded.members ∧
      DirectoryKeysAdded reserved reserved' (decoded.placed.map (·.key)) ∧
      (∀ member ∈ decoded.placed, DirectoryMemberFields rows imported member) ∧ rows'.names = rows.names ∧
      DirectoryReserveFrame input input' rows rows' (decoded.placed.map (·.key)) := by
  obtain ⟨decoded, parsed, ordinal, size, indices, hashes, decls, displays, flags, arities, ordinals,
    addresses, groups, sizes, wire, fresh, fields, names, frame, _⟩ := directory_block_placement_exact call
  exact ⟨decoded, parsed, ordinal, size, indices, hashes, decls, displays, flags, arities, ordinals,
    addresses, groups, sizes, wire, fresh, fields, names, frame⟩

/-- The independent block parser consumes the successful directory block at
the exact cursor returned by the member loop. -/
theorem directory_block_fields {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' children children' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved children block provenance =
      Result.ok (.Ok (), after, input', tail, rows', reserved', children')) :
    ∃ decoded, reads (readDirBlock (provenanceView provenance)) (remainingBytes r)
      decoded (remainingBytes tail) := by
  obtain ⟨b, read, _⟩ := directory_block_placement call
  exact ⟨b.record, read⟩

private abbrev ReadDirectoryResult :=
  core.result.Result parse.artifact.decls.Directory (error_ast.Error error.Diagnostic) ×
    parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows

private abbrev DirectoryReadLoopReturn :=
  ReadDirectoryResult ⊕ (parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Rows)

/-- The arrays emitted by the directory carry the same block and member order
as the independent parse. -/
def DirectoryColumns (prior out : parse.artifact.decls.Directory)
    (rows result : parse.artifact.arena.Rows) (blocks : List DirectoryBlockRead) : Prop :=
  out.groups.val = prior.groups.val ++ blocks.map (·.group) ∧
  out.sizes.val = prior.sizes.val ++ blocks.map (·.size) ∧
  result.declarations.val = rows.declarations.val ++ blocks.flatMap (fun b => b.placed.map (·.key)) ∧
  out.display.val = prior.display.val ++ blocks.flatMap (fun b => b.placed.map (·.display)) ∧
  out.generated.val = prior.generated.val ++ blocks.flatMap (fun b => b.placed.map (·.generated)) ∧
  out.arities.val = prior.arities.val ++ blocks.flatMap (fun b => b.placed.map (·.arity)) ∧
  out.blocks.val = prior.blocks.val ++ blocks.flatMap (fun b => b.placed.map (fun _ => b.ordinal)) ∧
  out.addresses.val = prior.addresses.val ++ blocks.flatMap (fun b => b.placed.map (fun p => (p.digest, p.member)))

def DirectoryMembersAligned (blocks : List DirectoryBlockRead) : Prop :=
  ∀ b ∈ blocks, b.members.length = b.size.val ∧
    b.placed.map (fun p => p.member.val) = List.range' 0 b.size.val ∧
    (∀ p ∈ b.placed, p.digest.val.map (fun w => UInt8.ofNat w.val) = b.digest.toArray.toList) ∧
    b.placed.map (·.wire) = b.members

/-- The state and parent columns at each successive block of a directory read. -/
inductive DirectoryBlockSteps :
    parse.Input → List U32 → List U32 → List DirectoryBlockRead → parse.Input → Prop
  | nil {s displays keys} : DirectoryBlockSteps s displays keys ([] : List DirectoryBlockRead) s
  | cons {s middle out displays keys block tail start}
      (startAt : start.val = keys.length)
      (placement : DirectoryPlacementSteps start s displays keys 0 block.placed middle)
      (rest : DirectoryBlockSteps middle (displays ++ block.placed.map (·.display))
        (keys ++ block.placed.map (·.key)) tail out) :
      DirectoryBlockSteps s displays keys (block :: tail) out

private def directoryReadLoopFields (provenance : parse.artifact.manifest.Provenance) (input : parse.Input)
    (reader : parse.artifact.wire.Reader) (prior : parse.artifact.decls.Directory)
    (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (reserved : ReservedKeys) (first count : Nat) : DirectoryReadLoopReturn → Prop
  | .inl (.Err _, _, _, _) => True
  | .inl (.Ok _, _, _, _) => False
  | .inr (out, output, tail, result) =>
    ∃ blocks : List DirectoryBlockRead,
      reads (readMany count (readDirBlock (provenanceView provenance))) (remainingBytes reader)
        (blocks.map DirectoryBlockRead.record) (remainingBytes tail) ∧
      blocks.map (fun b => b.ordinal.val) = List.range' (first + 1) count ∧
      DirectoryMembersAligned blocks ∧ DirectoryColumns prior out rows result blocks ∧
      DirectoryKeysFresh reserved (blocks.flatMap (fun b => b.placed.map (·.key))) ∧
      (∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields rows imported member) ∧
      result.names = rows.names ∧
      DirectoryReserveFrame input output rows result (blocks.flatMap (fun b => b.placed.map (·.key))) ∧
      DirectoryBlockSteps input prior.display.val rows.declarations.val blocks output

private theorem directory_blocks_read (imported : Slice parse.artifact.InstalledRows) :
    ∀ input reader rows provenance count directory reserved children block returned,
      parse.artifact.decls.read_directory_loop imported input reader rows provenance count directory reserved children
        block = Result.ok returned →
      directoryReadLoopFields provenance input reader directory rows imported reserved block.val
        (count.val - block.val) returned := by
  intro input reader rows provenance count directory reserved children block returned
  generalize measured : count.val - block.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input reader rows provenance count
      directory reserved children block returned with
  | ind remaining ih =>
    intro call
    rw [parse.artifact.decls.read_directory_loop] at call
    split at call
    · rename_i more
      simp only [lift, bind_ok] at call
      obtain ⟨number, indexed, call⟩ := bind_eq_ok call
      cases number with
      | Err _ =>
        simp only [bind_ok] at call
        cases Result.ok_injective call
        trivial
      | Ok number =>
        obtain ⟨step, readStep, call⟩ := bind_eq_ok call
        obtain ⟨⟨status, out, middle, nextReader, nextRows, nextReserved, nextChildren⟩, readBlock, readStep⟩ :=
          bind_eq_ok readStep
        cases status with
        | Err _ =>
          cases Result.ok_injective readStep
          cases Result.ok_injective call
          trivial
        | Ok accepted =>
          cases accepted
          cases Result.ok_injective readStep
          let next := block.wrapping_add 1#usize
          have more : block.val < count.val := more
          have advanced : next.val = block.val + 1 := usize_wrapping_succ_val block more (by scalar_tac)
          have shorter : count.val - next.val < remaining := by omega
          have rest := ih _ shorter middle nextReader nextRows provenance count out nextReserved nextChildren next
            returned rfl call
          cases returned with
          | inl stopped =>
            rcases stopped with ⟨status, _, _, _⟩
            cases status <;> exact rest
          | inr complete =>
            rcases complete with ⟨out, input', tail, rows'⟩
            obtain ⟨blocks, readRest, ordinals, aligned, columns, laterFresh, restFields, namesKept, restFrame, restSteps⟩ := rest
            obtain ⟨decoded, fields, blockAt, sizeAt, memberOrder, memberHashes, keyWrite, displayWrite,
              genWrite, arityWrite, blockWrite, addressWrite, groupWrite, sizeWrite, wire, headFresh, ownFields,
              namesStep, headFrame, _, headSteps⟩ := directory_block_placement_exact readBlock
            have ordinalAt : decoded.ordinal.val = block.val + 1 :=
              (congrArg UScalar.val blockAt).trans ((index32_value indexed).trans advanced)
            have len : remaining = (count.val - next.val) + 1 := by omega
            obtain ⟨groups, sizes, keys, displays, generations, arities, ords, addresses⟩ := columns
            refine ⟨decoded :: blocks, ?_, ?_, ?_, ?_, ?_, ?_, namesKept.trans namesStep, headFrame.append restFrame, ?_⟩
            · simp only [reads] at fields readRest ⊢
              rw [len]
              simp [readMany, List.map_cons, Bind.bind, StateT.bind, Pure.pure, StateT.pure, fields, readRest]
            · rw [List.map_cons, ordinalAt, ordinals, len, List.range'_succ, advanced]
            · intro b member
              rcases List.mem_cons.mp member with rfl | earlier
              · exact ⟨sizeAt, memberOrder, memberHashes, wire⟩
              · exact aligned b earlier
            · simp only [DirectoryColumns, List.map_cons, List.flatMap_cons, groups, sizes, keys, displays,
                generations, arities, ords, addresses, groupWrite, sizeWrite, keyWrite, displayWrite,
                genWrite, arityWrite, blockWrite, addressWrite, List.append_assoc, blockAt, List.singleton_append,
                and_self]
            · exact headFresh.1.append laterFresh headFresh.2.1 headFresh.2.2
            · intro b present member memberAt
              rcases List.mem_cons.mp present with rfl | earlier
              · exact ownFields member memberAt
              · have fields := restFields b earlier member memberAt
                unfold DirectoryMemberFields at fields ⊢
                obtain ⟨generated, arity, ref, same, resolved⟩ := fields
                exact ⟨generated, arity, ref, same, by
                  unfold parse.artifact.arena.resolve at resolved ⊢
                  simpa only [parse.artifact.arena.Rows.table, namesStep] using resolved⟩
            · refine .cons rfl headSteps ?_
              simpa only [displayWrite, keyWrite] using restSteps
    · rename_i done
      cases Result.ok_injective call
      have empty : remaining = 0 := by
        have bound : count.val ≤ block.val := Nat.le_of_not_gt done
        omega
      refine ⟨[], ?_, ?_, by simp [DirectoryMembersAligned], by simp [DirectoryColumns], by simp [DirectoryKeysFresh], by simp, rfl, ⟨⟨DeclarationFrame.refl _, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩, .nil⟩
      · rw [empty]; rfl
      · rw [empty]; rfl

def emptyDirectory : parse.artifact.decls.Directory :=
  ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

private theorem directory_block_rejected {prior after : parse.artifact.decls.Directory}
    {input output : parse.Input} {r tail : parse.artifact.wire.Reader}
    {imported : Slice parse.artifact.InstalledRows} {rows rows' : parse.artifact.arena.Rows}
    {reserved reserved' children children' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance} {error : error_ast.Error error.Diagnostic}
    (call : prior.read_block input r imported rows reserved children block provenance =
      .ok (.Err error, after, output, tail, rows', reserved', children')) :
    DirectoryNameEffects imported rows.names (alloc.vec.Vec.len rows.declarations) input
      prior.display.val rows.declarations.val 0 output := by
  unfold parse.artifact.decls.Directory.read_block at call
  obtain ⟨⟨groupResult, rGroup⟩, _, call⟩ := bind_eq_ok call
  cases groupResult with
  | Err _ =>
    cases Result.ok_injective call
    exact .nil
  | Ok group =>
    obtain ⟨⟨sizeResult, rCount⟩, _, call⟩ := bind_eq_ok call
    cases sizeResult with
    | Err _ =>
      cases Result.ok_injective call
      exact .nil
    | Ok size =>
      change (if size = 0#usize then _ else _) = _ at call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact .nil
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨step, sizeCheck, call⟩ := bind_eq_ok call
        cases step with
        | inr stopped =>
          split at sizeCheck
          · split at sizeCheck
            · obtain ⟨_, _, sizeCheck⟩ := bind_eq_ok sizeCheck
              cases Result.ok_injective sizeCheck
              cases Result.ok_injective call
              exact .nil
            · cases Result.ok_injective sizeCheck
          · cases Result.ok_injective sizeCheck
        | inl countTail =>
          obtain ⟨⟨addressResult, rDigest⟩, _, call⟩ := bind_eq_ok call
          cases addressResult with
          | Err _ =>
            cases Result.ok_injective call
            exact .nil
          | Ok addressBytes =>
            change (core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 addressBytes >>= _) = _ at call
            obtain ⟨address, converted, call⟩ := bind_eq_ok call
            change (core.result.Result.map_err
              parse.artifact.decls.Directory.read_block.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorShared0Str
              address () >>= _) = _ at call
            obtain ⟨checkedAddress, mapped, call⟩ := bind_eq_ok call
            cases checkedAddress with
            | Err _ =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              cases Result.ok_injective call
              exact .nil
            | Ok wireAddress =>
              change (alloc.vec.Vec.push prior.groups group >>= _) = _ at call
              obtain ⟨groups, _, call⟩ := bind_eq_ok call
              obtain ⟨sizes, _, call⟩ := bind_eq_ok call
              obtain ⟨result, loop, call⟩ := bind_eq_ok call
              cases result with
              | inl stopped =>
                cases Result.ok_injective call
                exact directory_members_read imported _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop
              | inr completed =>
                obtain ⟨_, _, _, _, _⟩ := completed
                cases Result.ok_injective call

/-- A directory read carries the name effects of its completed blocks and of
the member in which it stopped. -/
inductive DirectoryReadEffects (imported : Slice parse.artifact.InstalledRows) :
    parse.Input → parse.artifact.decls.Directory → parse.artifact.arena.Rows → parse.Input → Prop
  | nil {s dir rows} : DirectoryReadEffects imported s dir rows s
  | rejected {s out dir rows}
      (edits : DirectoryNameEffects imported rows.names (alloc.vec.Vec.len rows.declarations) s dir.display.val
        rows.declarations.val 0 out) : DirectoryReadEffects imported s dir rows out
  | accepted {s mid out prior next rows nextRows placed}
      (edits : DirectoryPlacementSteps (alloc.vec.Vec.len rows.declarations) s prior.display.val
        rows.declarations.val 0 placed mid)
      (decls : nextRows.declarations.val = rows.declarations.val ++ placed.map (·.key))
      (displays : ∀ member ∈ placed, DirectoryMemberFields rows imported member)
      (names : nextRows.names = rows.names)
      (following : DirectoryReadEffects imported mid next nextRows out) :
      DirectoryReadEffects imported s prior rows out

private def directoryLoopEffects (imported : Slice parse.artifact.InstalledRows) (input : parse.Input) (dir : parse.artifact.decls.Directory)
    (rows : parse.artifact.arena.Rows) : DirectoryReadLoopReturn → Prop
  | .inl (.Err _, output, _, _) => DirectoryReadEffects imported input dir rows output
  | .inl (.Ok _, _, _, _) => False
  | .inr (_, output, _, _) => DirectoryReadEffects imported input dir rows output

private theorem read_directory_loop_effects (imported : Slice parse.artifact.InstalledRows) :
    ∀ input reader rows provenance count directory reserved children block returned,
      parse.artifact.decls.read_directory_loop imported input reader rows provenance count directory reserved children
        block = Result.ok returned → directoryLoopEffects imported input directory rows returned := by
  partial_induct parse.artifact.decls.read_directory_loop
  intro next ih input reader rows provenance count directory reserved children block returned call
  dsimp only at call
  split at call
  · simp only [lift, bind_ok] at call
    obtain ⟨number, _, call⟩ := bind_eq_ok call
    cases number with
    | Err _ =>
      simp only [bind_ok] at call
      cases Result.ok_injective call
      exact .nil
    | Ok number =>
      obtain ⟨step, readStep, call⟩ := bind_eq_ok call
      obtain ⟨⟨status, out, middle, nextReader, nextRows, nextReserved, nextChildren⟩, readBlock, readStep⟩ :=
        bind_eq_ok readStep
      cases status with
      | Err _ =>
        cases Result.ok_injective readStep
        cases Result.ok_injective call
        exact .rejected (directory_block_rejected readBlock)
      | Ok accepted =>
        cases accepted
        cases Result.ok_injective readStep
        have rest := ih _ _ _ _ _ _ _ _ _ _ call
        obtain ⟨decoded, _, _, _, _, _, keys, _, _, _, _, _, _, _, _, _, memberFields, names, _, _, steps⟩ :=
          directory_block_placement_exact readBlock
        cases returned with
        | inl stopped =>
          obtain ⟨status, _, _, _⟩ := stopped
          cases status with
          | Ok _ => exact rest
          | Err _ => exact .accepted steps keys memberFields names rest
        | inr completed =>
          obtain ⟨_, _, _, _⟩ := completed
          exact .accepted steps keys memberFields names rest
  · cases Result.ok_injective call
    exact .nil

/-- The state changes of the directory phase are traced even if the directory is rejected. -/
theorem read_directory_effects {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {input output : parse.Input} {rows rows' : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance}
    {status : core.result.Result parse.artifact.decls.Directory (error_ast.Error error.Diagnostic)}
    (call : parse.artifact.decls.read_directory input r imported rows provenance =
      Result.ok (status, output, tail, rows')) :
    DirectoryReadEffects imported input emptyDirectory rows output := by
  unfold parse.artifact.decls.read_directory at call
  obtain ⟨⟨status, afterCount⟩, countCall, call⟩ := bind_eq_ok call
  cases status with
  | Err _ =>
    cases Result.ok_injective call
    exact .nil
  | Ok count =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨result, loop, call⟩ := bind_eq_ok call
    have effects := read_directory_loop_effects imported _ _ _ _ _ _ _ _ _ _ loop
    cases result with
    | inl stopped =>
      obtain ⟨status, _, _, _⟩ := stopped
      cases Result.ok_injective call
      cases status
      · exact effects.elim
      · exact effects
    | inr completed =>
      obtain ⟨_, _, _, _⟩ := completed
      cases Result.ok_injective call
      exact effects

/-- A successful directory read parses the same counted block sequence and
leaves the cursor at the first byte of the term table. -/
theorem directory_placement_steps {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {input output : parse.Input} {rows rows' : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance} {directory : parse.artifact.decls.Directory}
    (call : parse.artifact.decls.read_directory input r imported rows provenance = Result.ok (.Ok directory, output, tail, rows')) :
    ∃ blocks : List DirectoryBlockRead,
      reads (readVec 37 (readDirBlock (provenanceView provenance))) (remainingBytes r)
        (blocks.map DirectoryBlockRead.record) (remainingBytes tail) ∧
      blocks.map (fun b => b.ordinal.val) = List.range' 1 blocks.length ∧
      DirectoryMembersAligned blocks ∧
      DirectoryColumns emptyDirectory directory rows rows' blocks ∧
      (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields rows imported member) ∧
      DirectoryReserveFrame input output rows rows' (blocks.flatMap (fun b => b.placed.map (·.key))) ∧
      DirectoryBlockSteps input emptyDirectory.display.val rows.declarations.val blocks output := by
  unfold parse.artifact.decls.read_directory at call
  obtain ⟨⟨status, afterCount⟩, countCall, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok count =>
    obtain ⟨reserved, allocated, call⟩ := bind_eq_ok call
    obtain ⟨children, _, call⟩ := bind_eq_ok call
    obtain ⟨result, loop, call⟩ := bind_eq_ok call
    have fields := directory_blocks_read imported input afterCount rows provenance count _ reserved children 0#usize result loop
    cases result with
    | inl stopped =>
      cases Result.ok_injective call
      exact fields.elim
    | inr completed =>
      rcases completed with ⟨d, output', tail', rows''⟩
      cases Result.ok_injective call
      obtain ⟨blocks, readBlocks, positions, aligned, columns, fresh, members, _, frame, steps⟩ := fields
      have counted : readCount 37 (remainingBytes r) = some (count.val, remainingBytes afterCount) :=
        reader_count_fields (by decide : 0 < (37#usize).val) countCall
      have zero : (0#usize).val = 0 := rfl
      simp only [reads, zero, Nat.sub_zero] at readBlocks positions
      have len : blocks.length = count.val := by simpa using congrArg List.length positions
      exact ⟨blocks, by simp [reads, readVec, Bind.bind, StateT.bind, counted, readBlocks],
        by simpa only [len] using positions, aligned, columns, fresh.1, members, frame, steps⟩

/-- The counted directory parse and its emitted columns at the cursor returned by the reader. -/
theorem directory_placement {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {input output : parse.Input} {rows rows' : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance} {directory : parse.artifact.decls.Directory}
    (call : parse.artifact.decls.read_directory input r imported rows provenance = Result.ok (.Ok directory, output, tail, rows')) :
    ∃ blocks : List DirectoryBlockRead,
      reads (readVec 37 (readDirBlock (provenanceView provenance))) (remainingBytes r)
        (blocks.map DirectoryBlockRead.record) (remainingBytes tail) ∧
      blocks.map (fun b => b.ordinal.val) = List.range' 1 blocks.length ∧
      DirectoryMembersAligned blocks ∧
      DirectoryColumns emptyDirectory directory rows rows' blocks ∧
      (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields rows imported member) ∧
      DirectoryReserveFrame input output rows rows' (blocks.flatMap (fun b => b.placed.map (·.key))) := by
  obtain ⟨blocks, read, positions, aligned, columns, fresh, members, frame, _⟩ := directory_placement_steps call
  exact ⟨blocks, read, positions, aligned, columns, fresh, members, frame⟩


/-- The directory reserves keys in flattened order while retaining each member's
block ordinal and supplied address. -/
def directoryMembers (blocks : List DirectoryBlockRead) : List (U32 × DirectoryMemberRead) :=
  blocks.flatMap fun b => b.placed.map fun p => (b.ordinal, p)

def localDirectoryMember (sectionId : SectionId) (blocks : List DirectoryBlockRead)
    (address : RowAddress) : Option (U32 × DirectoryMemberRead) :=
  if address.sectionId = sectionId ∧ address.table = .decl then
    (directoryMembers blocks)[address.index]?
  else none

theorem localDirectoryMember.fields {rows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {sectionId : SectionId}
    {blocks : List DirectoryBlockRead} {address : RowAddress}
    {ordinal : U32} {member : DirectoryMemberRead}
    (fields : ∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields rows imported member)
    (hit : localDirectoryMember sectionId blocks address = some (ordinal, member)) :
    DirectoryMemberFields rows imported member := by
  unfold localDirectoryMember at hit
  split at hit
  · have included := List.mem_of_getElem? hit
    obtain ⟨block, selected, members⟩ := List.mem_flatMap.mp included
    obtain ⟨found, memberAt, equal⟩ := List.mem_map.mp members
    cases equal
    exact fields block selected _ memberAt
  · contradiction

/-- Each local declaration address identifies the row reserved at that flattened index,
its display and generated bit, and its separately supplied digest and member ordinal. -/
theorem DirectoryColumns.localMember {rows result : parse.artifact.arena.Rows}
    {directory : parse.artifact.decls.Directory} {sectionId : SectionId}
    {blocks : List DirectoryBlockRead} {address : RowAddress}
    {ordinal : U32} {member : DirectoryMemberRead}
    (columns : DirectoryColumns emptyDirectory directory rows result blocks)
    (hit : localDirectoryMember sectionId blocks address = some (ordinal, member)) :
    result.declarations.val[rows.declarations.val.length + address.index]? = some member.key ∧
    directory.display.val[address.index]? = some member.display ∧
    directory.generated.val[address.index]? = some member.generated ∧
    directory.arities.val[address.index]? = some member.arity ∧
    directory.blocks.val[address.index]? = some ordinal ∧
    directory.addresses.val[address.index]? = some (member.digest, member.member) := by
  unfold localDirectoryMember at hit
  split at hit
  · obtain ⟨_, _, keys, displays, flags, arities, ordinals, digests⟩ := columns
    have readColumn {α : Type} (f : U32 × DirectoryMemberRead → α) :
        ((directoryMembers blocks).map f)[address.index]? = some (f (ordinal, member)) := by
      simp only [List.getElem?_map, hit, Option.map_some]
    have flattenColumn {α : Type} (f : U32 × DirectoryMemberRead → α) :
        (directoryMembers blocks).map f =
          blocks.flatMap (fun b => b.placed.map fun p => f (b.ordinal, p)) := by
      simp [directoryMembers, List.map_flatMap, List.map_map, Function.comp_def]
    simp only [emptyDirectory, alloc.vec.Vec.new] at displays flags arities ordinals digests
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keys, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rw [← flattenColumn (·.2.key)]
      exact readColumn _
    · rw [displays, ← flattenColumn (·.2.display)]
      exact readColumn _
    · rw [flags, ← flattenColumn (·.2.generated)]
      exact readColumn _
    · rw [arities, ← flattenColumn (·.2.arity)]
      exact readColumn _
    · rw [ordinals, ← flattenColumn Prod.fst]
      exact readColumn _
    · rw [digests, ← flattenColumn (fun p => (p.2.digest, p.2.member))]
      exact readColumn _
  · contradiction

/-- The receiver's local declaration address map is injective on the reserved keys. -/
theorem localDirectoryMember_key_injective {sectionId : SectionId}
    {blocks : List DirectoryBlockRead} {left right : RowAddress}
    {leftOrdinal rightOrdinal : U32} {leftMember rightMember : DirectoryMemberRead}
    (fresh : (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup)
    (leftAt : localDirectoryMember sectionId blocks left = some (leftOrdinal, leftMember))
    (rightAt : localDirectoryMember sectionId blocks right = some (rightOrdinal, rightMember))
    (same : leftMember.key = rightMember.key) : left = right := by
  unfold localDirectoryMember at leftAt rightAt
  split at leftAt
  · rename_i leftAddress
    split at rightAt
    · rename_i rightAddress
      let keys := (directoryMembers blocks).map (fun p => p.2.key)
      have distinct : keys.Nodup := by
        simpa [keys, directoryMembers, List.map_flatMap, List.map_map, Function.comp_def] using fresh
      have leftKey : keys[left.index]? = some leftMember.key := by
        simp only [keys, List.getElem?_map, leftAt, Option.map_some]
      have rightKey : keys[right.index]? = some leftMember.key := by
        simp only [keys, List.getElem?_map, rightAt, Option.map_some, same]
      have indices := distinct.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp leftKey).1
        (leftKey.trans rightKey.symm)
      cases left
      cases right
      simp_all
    · contradiction
  · contradiction

/-- A successful directory read parses the same counted block sequence and
leaves the cursor at the first byte of the term table. -/
theorem directory_reads {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {input output : parse.Input} {rows rows' : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance} {directory : parse.artifact.decls.Directory}
    (call : parse.artifact.decls.read_directory input r imported rows provenance = Result.ok (.Ok directory, output, tail, rows')) :
    ∃ blocks, reads (readVec 37 (readDirBlock (provenanceView provenance))) (remainingBytes r)
      blocks (remainingBytes tail) := by
  obtain ⟨blocks, readsAt, _⟩ := directory_placement call
  exact ⟨blocks.map DirectoryBlockRead.record, readsAt⟩

/-- The actual acquisition's directory witness identifies the entries in its reserved
declaration array and in the address array handed to registration. -/
theorem ReaderBinds.directory_members {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ blocks : List DirectoryBlockRead,
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (blocks.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) ∧
      blocks.map (fun b => b.ordinal.val) = List.range' 1 blocks.length ∧
      DirectoryMembersAligned blocks ∧
      DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows blocks ∧
      (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
      ∀ sectionId address ordinal member,
        localDirectoryMember sectionId blocks address = some (ordinal, member) →
        call.addresses.val[address.index]? = some (member.digest, member.member) := by
  obtain ⟨blocks, read, ordinals, members, columns, fresh, fields, _⟩ := directory_placement call.replay.readDirectory
  refine ⟨blocks, read, ordinals, members, columns, fresh, fields, ?_⟩
  intro sectionId address ordinal member hit
  rw [call.replay.memberAddresses]
  exact (columns.localMember hit).2.2.2.2.2

/-- Through the declaration directory, the independent decoder reads exactly
the prefixStep consumed by a successful acquisition. -/
theorem ReaderBinds.directory_prefix {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (manifest : Manifest) (names : List NameRec) (levels : List LevelRec) (layout : List DirectoryBlockRead),
      manifest.tag = provenanceView tag ∧
      reads (do
        let hd ← readManifestPrefix
        let sparse ← readVec 36 readDependency
        let names ← readVec 1 readName
        let levels ← readVec 1 readLevel
        let blocks ← readVec 37 (readDirBlock hd.tag)
        pure ({ hd with sparse }, names, levels, blocks))
        (bytes.val.map fun b => UInt8.ofNat b.val) (manifest, names, levels, layout.map DirectoryBlockRead.record)
        (remainingBytes call.replay.dirTail) ∧
      (layout.map DirectoryBlockRead.record).map (fun b => b.members.length) =
        call.replay.directory.sizes.val.map UScalar.val ∧
      DirectoryMembersAligned layout ∧
      DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows layout ∧
      (layout.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ layout, ∀ member ∈ b.placed,
        DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
      StructuralReadsAt call.replay.initialRows call.replay.tables call.replay.imported.deref names levels ∧
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (layout.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) := by
  obtain ⟨manifest, _, manifestRead, _, _, provenance, _⟩ := call.manifest_fields
  obtain ⟨names, levels, _, namesRead, levelsRead, structural⟩ := read_tables_decoded call.replay.readTables
  obtain ⟨layout, directoryRead, _, aligned, columns, distinct, fields, _⟩ := directory_placement call.replay.readDirectory
  let blocks := layout.map DirectoryBlockRead.record
  have counts : blocks.map (fun b => b.members.length) = call.replay.directory.sizes.val.map UScalar.val := by
    rw [columns.2.1]
    simp only [emptyDirectory, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
      List.map_map, DirectoryBlockRead.record, Function.comp_def, blocks]
    exact List.map_congr_left (fun b present => (aligned b present).1)
  refine ⟨manifest, names, levels, layout, provenance, ?_, counts, aligned, columns, distinct, fields, structural, directoryRead⟩
  let input := bytes.val.map fun b => UInt8.ofNat b.val
  have inputAt : bytes.val.map (fun b => UInt8.ofNat b.val) = input := rfl
  simp only [reads, Bind.bind, StateT.bind, Pure.pure, StateT.pure, inputAt] at manifestRead ⊢
  cases gotHeader : readManifestPrefix input with
  | none => simp [gotHeader] at manifestRead
  | some data =>
    obtain ⟨header, afterHeader⟩ := data
    cases sparse : readVec 36 readDependency afterHeader with
    | none => simp [gotHeader, sparse] at manifestRead
    | some data =>
      obtain ⟨refs, afterRefs⟩ := data
      have parsed : ({ header with sparse := refs }, afterRefs) =
          (manifest, remainingBytes call.replay.refsTail) := by
        simpa [gotHeader, sparse] using manifestRead
      obtain ⟨manifestEq, refsTail⟩ := Prod.mk.inj parsed
      have tagEq : header.tag = provenanceView tag := by
        exact (congrArg Manifest.tag manifestEq).trans provenance
      simp only [reads] at namesRead levelsRead directoryRead
      simp only [sparse, Option.bind_some, refsTail, namesRead, levelsRead, tagEq, directoryRead]
      have rebuilt : { header with sparse := refs, tag := provenanceView tag } = manifest := by
        rw [← tagEq]
        exact manifestEq
      rw [rebuilt]

end Layered.Check.ModuleCodec
