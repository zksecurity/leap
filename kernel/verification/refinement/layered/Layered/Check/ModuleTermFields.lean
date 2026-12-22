import Layered.Check.ModuleTermWrites

/-! # The fields emitted for each term-table row -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val)

namespace Layered.Check.ModuleCodec

/-- Each universe argument is assigned a section row before that row is
appended to the term payload. -/
inductive ArgumentWrites : Encoder → List U32 → List Row → Encoder → Prop
  | nil {encoder} : ArgumentWrites encoder List.nil List.nil encoder
  | cons {before source rest encoded row wrote refs final}
      (level : before.level source = Result.ok (.Ok row, encoded))
      (reference : encoded.terms.row row = Result.ok wrote)
      (following : ArgumentWrites { encoded with terms := wrote } rest refs final) :
      ArgumentWrites before (source :: rest) (row :: refs) final

private theorem argument_writes (head : U32)
    (levels : expr_ast.universe_args.UniverseArgs) (ref : Row) (args : Slice U32)
    (input after : parse.Input) :
    ∀ encoder index output,
      parse.artifact.arena.Encoder.write_term_loop encoder head levels ref args index input after = Result.ok output →
      match output with
      | .inl (.Ok (), _) => False
      | .inl (.Err _, _) => True
      | .inr final => ∃ refs, ArgumentWrites encoder (args.val.drop index.val) refs final := by
  partial_induct parse.artifact.arena.Encoder.write_term_loop
  intro rec ih encoder index output written
  dsimp only at written
  split at written
  · obtain ⟨level, indexed, written⟩ := bind_eq_ok written
    obtain ⟨⟨status, encoded⟩, encodedAt, written⟩ := bind_eq_ok written
    cases status with
    | Err error => cases Result.ok_injective written; trivial
    | Ok row =>
      obtain ⟨next, wrote, written⟩ := bind_eq_ok written
      simp only [lift, bind_ok] at written
      let index1 := index.wrapping_add 1#usize
      have advance : index1.val = index.val + 1 :=
        usize_wrapping_succ_val index (slice_index_val indexed).1 (by scalar_tac)
      have following := ih _ _ _ written
      cases output with
      | inl rejected =>
        rcases rejected with ⟨status, _⟩
        cases status <;> exact following
      | inr final =>
        obtain ⟨refs, following⟩ := following
        rw [advance] at following
        obtain ⟨bound, selected⟩ := slice_index_val indexed
        change ∃ refs, ArgumentWrites _ _ refs _
        rw [List.drop_eq_getElem_cons bound]
        exact ⟨row :: refs, .cons (selected ▸ encodedAt) wrote following⟩
  · rename_i finished
    cases Result.ok_injective written
    have skipped : args.val.length ≤ index.val := by
      have bounds := le_of_not_gt finished
      change (Slice.len args).val ≤ index.val at bounds
      simpa only [Slice.len_val] using bounds
    rw [List.drop_eq_nil_iff.mpr skipped]
    exact ⟨[], .nil⟩

/-- The exact tag and ordered field writes of one term-table key. Compound
children already carry local indices at this boundary. -/
inductive TermFieldWrites (before : Encoder) : Node → Encoder → Prop
  | bound {index tag final}
      (tagAt : before.terms.byte 0#u8 = Result.ok tag)
      (indexAt : tag.u32 index = Result.ok final) :
      TermFieldWrites before (.Bound index) { before with terms := final }
  | sort {level encoded row tag final}
      (source : before.level level = Result.ok (.Ok row, encoded))
      (tagAt : encoded.terms.byte 1#u8 = Result.ok tag)
      (refAt : tag.row row = Result.ok final) :
      TermFieldWrites before (.Sort level) { encoded with terms := final }
  | const {head levels encoded row tag headEnd countStart countEnd args refs final}
      (source : before.declaration head = Result.ok (.Ok row, encoded))
      (tagAt : encoded.terms.byte 2#u8 = Result.ok tag)
      (refAt : tag.row row = Result.ok headEnd)
      (counted : expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref
        levels = Result.ok countStart)
      (count : headEnd.count (Slice.len countStart) = Result.ok (.Ok (), countEnd))
      (arguments : expr_ast.universe_args.UniverseArgs.as_slice levels = Result.ok args)
      (wrote : ArgumentWrites { encoded with terms := countEnd } args.val refs final) :
      TermFieldWrites before (.Const head levels) final
  | app {left right tag middle final}
      (tagAt : before.terms.byte 3#u8 = Result.ok tag)
      (leftAt : tag.row (ownRow left) = Result.ok middle)
      (rightAt : middle.row (ownRow right) = Result.ok final) :
      TermFieldWrites before (.App left right) { before with terms := final }
  | lam {left right tag middle final}
      (tagAt : before.terms.byte 4#u8 = Result.ok tag)
      (leftAt : tag.row (ownRow left) = Result.ok middle)
      (rightAt : middle.row (ownRow right) = Result.ok final) :
      TermFieldWrites before (.Lam left right) { before with terms := final }
  | pi {left right tag middle final}
      (tagAt : before.terms.byte 5#u8 = Result.ok tag)
      (leftAt : tag.row (ownRow left) = Result.ok middle)
      (rightAt : middle.row (ownRow right) = Result.ok final) :
      TermFieldWrites before (.Pi left right) { before with terms := final }
  | letE {typeId valueId bodyId tag typeEnd valueEnd final}
      (tagAt : before.terms.byte 6#u8 = Result.ok tag)
      (typeAt : tag.row (ownRow typeId) = Result.ok typeEnd)
      (valueAt : typeEnd.row (ownRow valueId) = Result.ok valueEnd)
      (bodyAt : valueEnd.row (ownRow bodyId) = Result.ok final) :
      TermFieldWrites before (.Let typeId valueId bodyId) { before with terms := final }
  | proj {parent field child row encoded tag parentEnd fieldEnd final}
      (source : before.declaration parent = Result.ok (.Ok row, encoded))
      (tagAt : encoded.terms.byte 7#u8 = Result.ok tag)
      (parentAt : tag.row row = Result.ok parentEnd)
      (fieldAt : parentEnd.u32 field = Result.ok fieldEnd)
      (childAt : fieldEnd.row (ownRow child) = Result.ok final) :
      TermFieldWrites before (.Proj parent field child) { encoded with terms := final }
  | nat {value supported tag final}
      (supt : before.address_literal_support (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok (.Ok (), supported))
      (tagAt : supported.terms.byte 8#u8 = Result.ok tag)
      (number : parse.artifact.arena.write_nat tag (alloc.sync.Arc.deref value) =
        Result.ok (.Ok (), final)) :
      TermFieldWrites before (.Nat value) { supported with terms := final }
  | str {value supported tag string bytes final}
      (supt : before.address_literal_support (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok (.Ok (), supported))
      (tagAt : supported.terms.byte 9#u8 = Result.ok tag)
      (asText : alloc.string.String.as_str (alloc.sync.Arc.deref value) = Result.ok string)
      (asBytes : core.str.Str.as_bytes string = Result.ok bytes)
      (text : tag.blob bytes = Result.ok (.Ok (), final)) :
      TermFieldWrites before (.Str value) { supported with terms := final }
  | byteArray {value supported tag bytes final}
      (supt : before.address_literal_support (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES) =
        Result.ok (.Ok (), supported))
      (tagAt : supported.terms.byte 10#u8 = Result.ok tag)
      (asBytes : alloc.vec.Vec.as_slice alloc.alloc.Global (alloc.sync.Arc.deref value) = Result.ok bytes)
      (payload : tag.blob bytes = Result.ok (.Ok (), final)) :
      TermFieldWrites before (.ByteArray value) { supported with terms := final }

open Lean.Parser.Tactic in
local macro "reduce_term_write " h:ident : tactic => do
  let arg : Lean.TSyntax `term := ⟨h.raw⟩
  let target ← `(locationHyp| $arg:term)
  let loc ← `(location| at $target:locationHyp)
  `(tactic| (try dsimp! only $loc:location
             try simp only [lift, bind_ok, Aeneas.Std.bind_assoc, parse.artifact.arena.local] $loc:location
             try dsimp! only $loc:location))

/-- A successful key write emits exactly the fields of its term constructor. -/
theorem write_term_fields {before final : Encoder} {node : Node}
    (written : before.write_term node = Result.ok (.Ok (), final)) : TermFieldWrites before node final := by
  unfold parse.artifact.arena.Encoder.write_term at written
  cases node
  all_goals reduce_term_write written
  case Bound =>
    obtain ⟨_, tag, written⟩ := bind_eq_ok written
    obtain ⟨_, index, written⟩ := bind_eq_ok written
    cases Result.ok_injective written
    exact .bound tag index
  case Free =>
    obtain ⟨_, _, written⟩ := bind_eq_ok written
    cases congrArg Prod.fst (Result.ok_injective written)
  case «Sort» =>
    obtain ⟨⟨status, _⟩, source, written⟩ := bind_eq_ok written
    cases status with
    | Err error =>
      reduce_term_write written
      cases congrArg Prod.fst (Result.ok_injective written)
    | Ok row =>
      reduce_term_write written
      obtain ⟨_, tag, written⟩ := bind_eq_ok written
      obtain ⟨_, ref, written⟩ := bind_eq_ok written
      cases Result.ok_injective written
      exact .sort source tag ref
  case Const =>
    obtain ⟨⟨status, _⟩, source, written⟩ := bind_eq_ok written
    cases status with
    | Err error =>
      reduce_term_write written
      cases congrArg Prod.fst (Result.ok_injective written)
    | Ok row =>
      reduce_term_write written
      obtain ⟨_, tag, written⟩ := bind_eq_ok written
      obtain ⟨_, ref, written⟩ := bind_eq_ok written
      obtain ⟨_, countStart, written⟩ := bind_eq_ok written
      obtain ⟨⟨status, _⟩, count, written⟩ := bind_eq_ok written
      cases status with
      | Err error =>
        reduce_term_write written
        cases congrArg Prod.fst (Result.ok_injective written)
      | Ok done =>
        cases done
        reduce_term_write written
        obtain ⟨_, arguments, written⟩ := bind_eq_ok written
        obtain ⟨result, loop, written⟩ := bind_eq_ok written
        cases result with
        | inl rejected =>
          rcases rejected with ⟨status, _⟩
          cases status with
          | Err error =>
            reduce_term_write written
            cases congrArg Prod.fst (Result.ok_injective written)
          | Ok done =>
            cases done
            exact (argument_writes _ _ _ _ _ _ _ _ _ loop).elim
        | inr output =>
          reduce_term_write written
          cases Result.ok_injective written
          obtain ⟨refs, fields⟩ := argument_writes _ _ _ _ _ _ _ _ _ loop
          exact .const source tag ref countStart count arguments (by simpa using fields)
  case Let =>
    obtain ⟨_, tag, written⟩ := bind_eq_ok written
    obtain ⟨_, typeId, written⟩ := bind_eq_ok written
    obtain ⟨_, valueId, written⟩ := bind_eq_ok written
    obtain ⟨_, bodyId, written⟩ := bind_eq_ok written
    cases Result.ok_injective written
    exact .letE tag typeId valueId bodyId
  case Proj =>
    obtain ⟨⟨status, _⟩, source, written⟩ := bind_eq_ok written
    cases status with
    | Err error =>
      reduce_term_write written
      cases congrArg Prod.fst (Result.ok_injective written)
    | Ok row =>
      reduce_term_write written
      obtain ⟨_, tag, written⟩ := bind_eq_ok written
      obtain ⟨_, parent, written⟩ := bind_eq_ok written
      obtain ⟨_, field, written⟩ := bind_eq_ok written
      obtain ⟨_, child, written⟩ := bind_eq_ok written
      cases Result.ok_injective written
      exact .proj source tag parent field child
  case Nat =>
    obtain ⟨⟨status, _⟩, supported, written⟩ := bind_eq_ok written
    cases status with
    | Err error =>
      reduce_term_write written
      cases congrArg Prod.fst (Result.ok_injective written)
    | Ok done =>
      cases done
      reduce_term_write written
      obtain ⟨_, tag, written⟩ := bind_eq_ok written
      obtain ⟨⟨status, _⟩, number, written⟩ := bind_eq_ok written
      cases status with
      | Err error =>
        reduce_term_write written
        cases congrArg Prod.fst (Result.ok_injective written)
      | Ok done =>
        cases done
        reduce_term_write written
        cases Result.ok_injective written
        exact .nat supported tag number
  case Str =>
    obtain ⟨⟨status, _⟩, supported, written⟩ := bind_eq_ok written
    cases status with
    | Err error =>
      reduce_term_write written
      cases congrArg Prod.fst (Result.ok_injective written)
    | Ok done =>
      cases done
      reduce_term_write written
      obtain ⟨_, tag, written⟩ := bind_eq_ok written
      obtain ⟨_, asText, written⟩ := bind_eq_ok written
      obtain ⟨_, asBytes, written⟩ := bind_eq_ok written
      obtain ⟨⟨status, _⟩, text, written⟩ := bind_eq_ok written
      cases status with
      | Err error =>
        reduce_term_write written
        cases congrArg Prod.fst (Result.ok_injective written)
      | Ok done =>
        cases done
        reduce_term_write written
        cases Result.ok_injective written
        exact .str supported tag asText asBytes text
  case ByteArray =>
    obtain ⟨⟨status, _⟩, supported, written⟩ := bind_eq_ok written
    cases status with
    | Err error =>
      reduce_term_write written
      cases congrArg Prod.fst (Result.ok_injective written)
    | Ok done =>
      cases done
      reduce_term_write written
      obtain ⟨_, tag, written⟩ := bind_eq_ok written
      obtain ⟨_, asBytes, written⟩ := bind_eq_ok written
      obtain ⟨⟨status, _⟩, payload, written⟩ := bind_eq_ok written
      cases status with
      | Err error =>
        reduce_term_write written
        cases congrArg Prod.fst (Result.ok_injective written)
      | Ok done =>
        cases done
        reduce_term_write written
        cases Result.ok_injective written
        exact .byteArray supported tag asBytes payload
  all_goals
    obtain ⟨_, tag, written⟩ := bind_eq_ok written
    obtain ⟨_, left, written⟩ := bind_eq_ok written
    obtain ⟨_, right, written⟩ := bind_eq_ok written
    cases Result.ok_injective written
    first | exact .app tag left right | exact .lam tag left right | exact .pi tag left right

end Layered.Check.ModuleCodec
