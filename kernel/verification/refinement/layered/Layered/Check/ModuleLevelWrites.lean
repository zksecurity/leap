import Layered.Check.ModuleNameWrites
import Layered.Check.ModuleTableRows

/-! # Universe operands and rows at the section encoder -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val vec_index_val)
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check.ModuleCodec

abbrev Universe := level_ast.Univ
abbrev Row := parse.artifact.wire.Row

noncomputable section

private abbrev Pending := alloc.vec.Vec (U32 × Bool)

abbrev levelRowIndex (encoder : Encoder) (id : U32) : Result U32 :=
  std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
    core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
    core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher encoder.level_ids id

abbrev levelIdPresent (encoder : Encoder) (source : U32) : Result Bool :=
  std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
    U32.Insts.CoreHashHash core.cmp.EqU32 encoder.level_ids source

abbrev rememberLevel (encoder : Encoder) (source localId : U32) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher encoder.level_ids source localId

abbrev levelNode (encoder : Encoder) (source : U32) : Result Universe := do
  let index ← lift (UScalar.cast .Usize source)
  verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record encoder.input.t.u.levels index

/-- The parameter flag is read from the same existing universe row as the
child reference. -/
def levelChildFlag (encoder : Encoder) (child : U32) : Result Bool := do
  let row ← levelRowIndex encoder child
  let index ← lift (UScalar.cast .Usize row)
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
    encoder.rows.level_parameters index

def levelFlagBranch (encoder : Encoder) : Universe → Result ((U32 × U32) ⊕ Bool)
  | .Zero => Result.ok (.inr false)
  | .Param _ => Result.ok (.inr true)
  | .Succ child => do
    let flag ← levelChildFlag encoder child
    Result.ok (.inr flag)
  | .Max left right | .IMax left right => Result.ok (.inl (left, right))

def levelFlag (encoder : Encoder) (node : Universe) : Result Bool := do
  let branch ← levelFlagBranch encoder node
  match branch with
  | .inr flag => Result.ok flag
  | .inl (left, right) =>
    let flag ← levelChildFlag encoder left
    if flag then Result.ok true else levelChildFlag encoder right

/-- A universe key writes references to its structural name or earlier
universe rows in child order. -/
inductive LevelFieldWrites (before : Encoder) : Universe → Encoder → Prop
  | zero {out} (tag : before.levels.byte 0#u8 = Result.ok out) :
      LevelFieldWrites before .Zero { before with levels := out }
  | param {parameter row named tag out}
      (nameAt : before.name parameter = Result.ok (.Ok row, named))
      (tagAt : named.levels.byte 1#u8 = Result.ok tag)
      (refAt : tag.row row = Result.ok out) :
      LevelFieldWrites before (.Param parameter) { named with levels := out }
  | succ {child id tag out}
      (tagAt : before.levels.byte 2#u8 = Result.ok tag)
      (childAt : levelRowIndex before child = Result.ok id)
      (refAt : tag.row (ownRow id) = Result.ok out) :
      LevelFieldWrites before (.Succ child) { before with levels := out }
  | max {left right idLeft idRight tag middle out}
      (tagAt : before.levels.byte 3#u8 = Result.ok tag)
      (leftAt : levelRowIndex before left = Result.ok idLeft)
      (leftRef : tag.row (ownRow idLeft) = Result.ok middle)
      (rightAt : levelRowIndex before right = Result.ok idRight)
      (rightRef : middle.row (ownRow idRight) = Result.ok out) :
      LevelFieldWrites before (.Max left right) { before with levels := out }
  | imax {left right idLeft idRight tag middle out}
      (tagAt : before.levels.byte 4#u8 = Result.ok tag)
      (leftAt : levelRowIndex before left = Result.ok idLeft)
      (leftRef : tag.row (ownRow idLeft) = Result.ok middle)
      (rightAt : levelRowIndex before right = Result.ok idRight)
      (rightRef : middle.row (ownRow idRight) = Result.ok out) :
      LevelFieldWrites before (.IMax left right) { before with levels := out }

/-- Each written universe row records the source node and its actual local
index. The flag table grows in step with the level table. -/
inductive LevelWriteSteps : Encoder → Encoder → Prop
  | nil {encoder} : LevelWriteSteps encoder encoder
  | cons {before written final source node id flag levels parameters previous memo}
      (fresh : levelIdPresent before source = Result.ok false)
      (reads : levelNode before source = Result.ok node)
      (fields : LevelFieldWrites before node written)
      (index : id.val = written.rows.levels.val.length)
      (appended : levels.val = written.rows.levels.val ++ [source])
      (parameter : levelFlag written node = Result.ok flag)
      (flags : parameters.val = written.rows.level_parameters.val ++ [flag])
      (remember : rememberLevel written source id = Result.ok (previous, memo))
      (following : LevelWriteSteps
        { written with
          rows := { written.rows with levels := levels, level_parameters := parameters }
          level_ids := memo } final) :
      LevelWriteSteps before final

private abbrev FailedLevelWrite :=
  core.result.Result Row (error_ast.Error error.Diagnostic) × Encoder

private def LevelFieldResult (before : Encoder) (node : Universe) (rest : Pending) :
    (Encoder × Pending × Universe) ⊕ FailedLevelWrite → Prop
  | .inl (written, next, node') => next = rest ∧ node' = node ∧ LevelFieldWrites before node written
  | .inr (.Err _, _) => True
  | .inr (.Ok _, _) => False

open Lean.Parser.Tactic in
local macro "normalize_level_write " h:ident : tactic => do
  let arg : Lean.TSyntax `term := ⟨h.raw⟩
  let target ← `(locationHyp| $arg:term)
  let loc ← `(location| at $target:locationHyp)
  `(tactic| (try dsimp! only $loc:location
             try simp only [lift, bind_ok, Aeneas.Std.bind_assoc, parse.artifact.arena.local,
                 ite_true, ite_false, Bool.false_eq_true]
               $loc:location
             try dsimp! only $loc:location))

private theorem level_loop_steps (root : U32) :
    ∀ pending encoder row final,
      parse.artifact.arena.Encoder.level_loop pending encoder root = Result.ok (.Ok row, final) →
      LevelWriteSteps encoder final ∧ row.slot = parse.artifact.wire.SELF_SLOT ∧
        levelRowIndex final root = Result.ok row.index := by
  partial_induct parse.artifact.arena.Encoder.level_loop
  intro rec ih pending encoder row final call
  dsimp only at call
  obtain ⟨⟨item, stack⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    obtain ⟨_, found, call⟩ := bind_eq_ok call
    normalize_level_write call
    cases Result.ok_injective call
    exact ⟨.nil, rfl, found⟩
  | some todo =>
    rcases todo with ⟨source, ready⟩
    obtain ⟨present, presentAt, call⟩ := bind_eq_ok call
    cases present
    case true =>
      simp only [ite_true] at call
      exact ih _ _ _ _ call
    case false =>
      simp only [Bool.false_eq_true, ite_false] at call
      obtain ⟨index, cast, call⟩ := bind_eq_ok call
      obtain ⟨node, read, call⟩ := bind_eq_ok call
      cases ready
      case false =>
        simp only [Bool.false_eq_true, ite_false] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases node
        all_goals normalize_level_write call
        all_goals try exact ih _ _ _ _ call
        case Succ =>
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          exact ih _ _ _ _ call
        all_goals
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          exact ih _ _ _ _ call
      case true =>
        simp only [ite_true] at call
        obtain ⟨raw, fieldCall, call⟩ := bind_eq_ok call
        obtain ⟨emitted, normalized, call⟩ := bind_eq_ok call
        have fields : LevelFieldResult encoder node stack emitted := by
          cases node
          all_goals normalize_level_write fieldCall
          case Zero =>
            obtain ⟨_, tag, fieldCall⟩ := bind_eq_ok fieldCall
            cases Result.ok_injective fieldCall
            normalize_level_write normalized
            cases Result.ok_injective normalized
            exact ⟨rfl, rfl, .zero tag⟩
          case Param =>
            obtain ⟨⟨status, _⟩, nameCall, fieldCall⟩ := bind_eq_ok fieldCall
            cases status with
            | Err error =>
              normalize_level_write fieldCall
              cases Result.ok_injective fieldCall
              normalize_level_write normalized
              cases Result.ok_injective normalized
              trivial
            | Ok ref =>
              normalize_level_write fieldCall
              obtain ⟨_, tag, fieldCall⟩ := bind_eq_ok fieldCall
              obtain ⟨_, field, fieldCall⟩ := bind_eq_ok fieldCall
              cases Result.ok_injective fieldCall
              normalize_level_write normalized
              cases Result.ok_injective normalized
              exact ⟨rfl, rfl, .param nameCall tag field⟩
          case Succ =>
            obtain ⟨_, tag, fieldCall⟩ := bind_eq_ok fieldCall
            obtain ⟨_, indexed, fieldCall⟩ := bind_eq_ok fieldCall
            obtain ⟨_, field, fieldCall⟩ := bind_eq_ok fieldCall
            cases Result.ok_injective fieldCall
            normalize_level_write normalized
            cases Result.ok_injective normalized
            exact ⟨rfl, rfl, .succ tag indexed field⟩
          all_goals
            cases Result.ok_injective fieldCall
            normalize_level_write normalized
            obtain ⟨_, tag, normalized⟩ := bind_eq_ok normalized
            obtain ⟨_, leftIndex, normalized⟩ := bind_eq_ok normalized
            obtain ⟨_, leftField, normalized⟩ := bind_eq_ok normalized
            obtain ⟨_, rightIndex, normalized⟩ := bind_eq_ok normalized
            obtain ⟨_, rightField, normalized⟩ := bind_eq_ok normalized
            cases Result.ok_injective normalized
            first
            | exact ⟨rfl, rfl, .max tag leftIndex leftField rightIndex rightField⟩
            | exact ⟨rfl, rfl, .imax tag leftIndex leftField rightIndex rightField⟩
        rcases emitted with ⟨written, remaining, decodedNode⟩ | ⟨rejected, output⟩
        · obtain ⟨hStack, hNode, fields⟩ := fields
          subst decodedNode
          subst remaining
          normalize_level_write call
          obtain ⟨status, counted, call⟩ := bind_eq_ok call
          cases status with
          | Err error =>
            normalize_level_write call
            cases congrArg Prod.fst (Result.ok_injective call)
          | Ok id =>
            dsimp! only at call
            obtain ⟨branch, hBranch, call⟩ := bind_eq_ok call
            obtain ⟨flag, hFlag, call⟩ := bind_eq_ok call
            have hParameter : levelFlag written node = Result.ok flag := by
              have selected : levelFlagBranch written node = Result.ok branch := by
                cases node <;> simpa [levelFlagBranch, levelChildFlag, levelRowIndex, lift,
                  bind_ok, Aeneas.Std.bind_assoc] using hBranch
              unfold levelFlag
              rw [selected, bind_ok]
              rcases branch with ⟨left, right⟩ | accepted
              · simpa [levelChildFlag, levelRowIndex, lift, bind_ok, Aeneas.Std.bind_assoc] using hFlag
              · exact hFlag
            obtain ⟨parameters, flags, call⟩ := bind_eq_ok call
            obtain ⟨levels, appended, call⟩ := bind_eq_ok call
            obtain ⟨⟨previous, memo⟩, remember, call⟩ := bind_eq_ok call
            normalize_level_write call
            obtain ⟨following, slot, rootAt⟩ := ih _ _ _ _ call
            have reads : levelNode encoder source = Result.ok node := by
              simp only [levelNode, cast, bind_ok]; exact read
            exact ⟨.cons presentAt reads fields (by simpa using index32_value counted) (vec_push_val appended)
              hParameter (vec_push_val flags) remember following, slot, rootAt⟩
        · cases rejected with
          | Err error =>
            normalize_level_write call
            cases congrArg Prod.fst (Result.ok_injective call)
          | Ok impossible => exact fields.elim

/-- Successful level encoding returns the local index of its source level and
retains the exact component writes. -/
theorem level_write_steps {before final : Encoder} {root : U32} {row : Row}
    (call : before.level root = Result.ok (.Ok row, final)) :
    LevelWriteSteps before final ∧ row.slot = parse.artifact.wire.SELF_SLOT ∧
      levelRowIndex final root = Result.ok row.index := by
  unfold parse.artifact.arena.Encoder.level at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact level_loop_steps _ _ _ _ _ call

/-- Universe row writes preserve the sender input and the term payload. -/
theorem LevelWriteSteps.term_frame {before final : Encoder}
    (steps : LevelWriteSteps before final) :
    final.input = before.input ∧ final.terms = before.terms ∧
      final.rows.terms = before.rows.terms ∧ final.addresses = before.addresses := by
  induction steps with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ _ fields _ _ _ _ _ _ ih =>
    cases fields with
    | param encoded _ _ =>
      obtain ⟨names, _, _⟩ := name_write_steps encoded
      have frame := names.term_frame
      exact ⟨ih.1.trans frame.1, ih.2.1.trans frame.2.1, ih.2.2.1.trans frame.2.2.1,
        ih.2.2.2.trans frame.2.2.2.2.2.2⟩
    | zero _ | succ _ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ => exact ih

/-- Every saved level ID selects the original handle in the level table, and
its flag table has the same number of entries. -/
def LevelMemoSound (encoder : Encoder) : Prop :=
  encoder.rows.level_parameters.val.length = encoder.rows.levels.val.length ∧
    ∀ source index, fmLook encoder.level_ids.contents source = some index →
      encoder.rows.levels.val[index.val]? = some source

theorem LevelMemoSound.selected {encoder : Encoder} {source index : U32}
    (sound : LevelMemoSound encoder) (call : levelRowIndex encoder source = Result.ok index) :
    encoder.rows.levels.val[index.val]? = some source := by
  unfold levelRowIndex std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index at call
  obtain ⟨entry, lookedUp, call⟩ := bind_eq_ok call
  cases entry with
  | none => simp at call
  | some value =>
    cases Result.ok_injective call
    rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
      U32.Insts.CoreHashHash lawfulEq_u32] at lookedUp
    exact sound.2 _ _ (Result.ok_injective lookedUp)

private theorem LevelFieldWrites.memo_sound {before written : Encoder} {node : Universe}
    (fields : LevelFieldWrites before node written) (sound : LevelMemoSound before) :
    LevelMemoSound written := by
  cases fields with
  | param read _ _ =>
    obtain ⟨names, _, _⟩ := name_write_steps read
    obtain ⟨levels, flags, memo⟩ := names.level_frame
    unfold LevelMemoSound at sound ⊢
    simpa only [levels, flags, memo] using sound
  | zero _ | succ _ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ => exact sound

private theorem LevelMemoSound.append {before : Encoder} {source index : U32}
    {flag : Bool} {levels : alloc.vec.Vec U32} {parameters : alloc.vec.Vec Bool} {previous memo}
    (sound : LevelMemoSound before) (allocated : index.val = before.rows.levels.val.length)
    (appended : levels.val = before.rows.levels.val ++ [source])
    (flags : parameters.val = before.rows.level_parameters.val ++ [flag])
    (inserted : rememberLevel before source index = Result.ok (previous, memo)) :
    LevelMemoSound { before with
      rows := { before.rows with levels, level_parameters := parameters }
      level_ids := memo } := by
  obtain ⟨updated, _⟩ := hm_insert _ core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 inserted
  refine ⟨by simp only [flags, appended, List.length_append, List.length_singleton, sound.1], ?_⟩
  intro key row lookup
  change fmLook memo.contents key = some row at lookup
  rw [updated] at lookup
  change levels.val[row.val]? = some key
  by_cases same : key = source
  · subst key
    rw [Function.update_self] at lookup
    cases Option.some.inj lookup
    simp [appended, allocated]
  · rw [Function.update_of_ne same] at lookup
    have earlier := sound.2 _ _ lookup
    rwa [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp earlier).1]

theorem LevelWriteSteps.memo_sound {before final : Encoder}
    (steps : LevelWriteSteps before final) (sound : LevelMemoSound before) : LevelMemoSound final := by
  induction steps with
  | nil => exact sound
  | cons _ _ fields index appended _ flags remember _ ih =>
    exact ih ((fields.memo_sound sound).append index appended flags remember)

private theorem levelChildFlag.closed {encoder : Encoder} {child : U32}
    (memo : LevelMemoSound encoder) (localOK : LocalUniversesOK encoder.input.t.u.levels encoder.rows)
    (call : levelChildFlag encoder child = Result.ok false) : LevelClosedA (arenaCell encoder.input.t.u.levels) child := by
  unfold levelChildFlag at call
  obtain ⟨row, rowAt, call⟩ := bind_eq_ok call
  simp only [lift, bind_ok] at call
  rw [alloc.vec.Vec.index_slice_index] at call
  obtain ⟨within, flag⟩ := vec_index_val call
  have offset : (UScalar.cast .Usize row).val = row.val := by scalar_tac
  have bit : encoder.rows.level_parameters.val[row.val]? = some false := by
    rw [← offset, List.getElem?_eq_getElem within, ← flag]
  exact (localOK.2 _ _ _ (memo.selected rowAt) bit).2 rfl

private theorem levelFlag.closed {encoder : Encoder} {node : Universe} {key : U32}
    (memo : LevelMemoSound encoder) (localOK : LocalUniversesOK encoder.input.t.u.levels encoder.rows)
    (cell : arenaCell encoder.input.t.u.levels key.val = some node)
    (call : levelFlag encoder node = Result.ok false) : LevelClosedA (arenaCell encoder.input.t.u.levels) key := by
  cases node with
  | Zero => exact .zero cell
  | Param _ => simp [levelFlag, levelFlagBranch, bind_ok] at call
  | Succ child =>
    simp only [levelFlag, levelFlagBranch] at call
    obtain ⟨branch, computed, returned⟩ := bind_eq_ok call
    obtain ⟨flag, checked, branchAt⟩ := bind_eq_ok computed
    cases Result.ok_injective branchAt
    cases Result.ok_injective returned
    exact .succ cell (levelChildFlag.closed memo localOK checked)
  | Max left right | IMax left right =>
    simp only [levelFlag, levelFlagBranch, bind_ok] at call
    obtain ⟨flag, leftAt, call⟩ := bind_eq_ok call
    cases flag with
    | true => simp at call
    | false =>
      have lhs := levelChildFlag.closed memo localOK leftAt
      have rhs := levelChildFlag.closed memo localOK call
      first | exact .max cell lhs rhs | exact .imax cell lhs rhs

/-- The writer preserves the attachment of level flags to live source handles. -/
theorem LevelWriteSteps.universe_store {before after : Encoder} (steps : LevelWriteSteps before after)
    (wf : LevelArenaWF before.input.t.u.levels) (memo : LevelMemoSound before)
    (localOK : LocalUniversesOK before.input.t.u.levels before.rows) :
    LevelMemoSound after ∧ LocalUniversesOK after.input.t.u.levels after.rows := by
  induction steps with
  | nil => exact ⟨memo, localOK⟩
  | @cons before written final source node id flag levels parameters previous table
      _ sourceAt fields index appended parameter flags remembered _ ih =>
    have writtenInput : written.input = before.input := by
      cases fields with
      | param named _ _ => exact (name_write_steps named).1.term_frame.1
      | zero _ | succ _ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ => rfl
    have earlier : LocalUniversesOK written.input.t.u.levels written.rows := by
      cases fields with
      | param named _ _ =>
        obtain ⟨writes, _, _⟩ := name_write_steps named
        obtain ⟨levelAt, flagsAt, _⟩ := writes.level_frame
        have inputAt := writes.term_frame.1
        simpa only [LocalUniversesOK, inputAt, levelAt, flagsAt] using localOK
      | zero _ | succ _ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ => exact localOK
    have read := sourceAt
    simp only [levelNode, lift, bind_ok] at read
    have cell := Leap.EndStatement.arenaCell_of_index read
    have address : (UScalar.cast .Usize source).val = source.val := by scalar_tac
    rw [address] at cell
    have writtenCell : arenaCell written.input.t.u.levels source.val = some node := by rwa [writtenInput]
    have writtenWF : LevelArenaWF written.input.t.u.levels := by rwa [writtenInput]
    have writtenMemo := fields.memo_sound memo
    have entry : UniverseRowOK written.input.t.u.levels source flag :=
      ⟨(by
        by_contra hge
        rw [writtenWF.mem.past _ (Nat.le_of_not_lt hge)] at writtenCell
        cases writtenCell), fun closed =>
        levelFlag.closed writtenMemo earlier writtenCell (closed ▸ parameter)⟩
    exact ih writtenWF (writtenMemo.append index appended flags remembered) (earlier.append appended flags entry)

end

end Layered.Check.ModuleCodec
