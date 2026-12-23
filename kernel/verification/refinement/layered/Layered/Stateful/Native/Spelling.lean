import Layered.Session.Spelling
import Layered.Check.EngineWorld

/-! Native spellings for two-component literal and arithmetic operations. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint Leap.EndStatement
open Layered.Terms Layered.Check Layered.Session Layered.Nbe

namespace Layered.Stateful.Native

private theorem stringOfBytes {bytes : Str} {text : String}
    (utf : strToUTF8? bytes = some text) : StdModel.stringOfStr bytes = .ok text := by
  unfold strToUTF8? at utf
  have ba : ByteArray.mk (bytes.val.map fun b => UInt8.ofNat b.val).toArray =
      ByteArray.mk (bytes.val.toArray.map fun b => b.val.toUInt8) := by
    congr 1
    simp [Nat.toUInt8]
  simp only [StdModel.stringOfStr, ba, utf]

theorem spellingTwoStrings {ev : env.Environment} {n : U32} {base label : String}
    (fits : base.toByteArray.size ≤ U32.max) (plain : base ≠ "_private")
    (denotes : NameKeyDenotes (arenaCell ev.name_keys) n (.str (.str .anonymous base) label)) :
    native.spelling ev n = .ok ((base ++ ".") ++ label) := by
  cases denotes with
  | str outer bytes outerPrefix =>
    rename_i middle piece
    cases outerPrefix with
    | str inner baseBytes root =>
      rename_i rootId basePart
      cases root with
      | root rootCell =>
        have readOuter := Terms.arena_index_of_cell (i := UScalar.cast .Usize n) (by rwa [cast_usize_val])
        have readInner := Terms.arena_index_of_cell (i := UScalar.cast .Usize middle) (by rwa [cast_usize_val])
        have readRoot := Terms.arena_index_of_cell (i := UScalar.cast .Usize rootId) (by rwa [cast_usize_val])
        have fp : alloc.string.String.Insts.CoreConvertFromShared0Str.from piece = .ok label :=
          stringOfBytes bytes
        have fn : alloc.string.String.Insts.CoreConvertFromShared0Str.from basePart = .ok base :=
          stringOfBytes baseBytes
        have max2 : 2 ≤ Usize.max := by
          have := Layered.Terms.u32_max_le_usize_max
          rw [U32.max_eq] at this
          omega
        let parts1 : alloc.vec.Vec (Bool × String) := .from [(false, label)] (by simp; omega)
        let parts2 : alloc.vec.Vec (Bool × String) := .from [(false, label), (false, base)] (by simpa using max2)
        have push1 : alloc.vec.Vec.push (alloc.vec.Vec.new (Bool × String)) (false, label) = .ok parts1 := by
          unfold alloc.vec.Vec.push
          simp [alloc.vec.Vec.new, parts1, U32.max_eq]
        have push2 : alloc.vec.Vec.push parts1 (false, base) = .ok parts2 := by
          unfold alloc.vec.Vec.push
          simp [parts1, parts2, U32.max_eq, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
        have readKeys : native.spelling_loop0 n ev.name_keys (alloc.vec.Vec.new (Bool × String)) = .ok (rootId, parts2) := by
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize n) = _ at readOuter
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize middle) = _ at readInner
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize rootId) = _ at readRoot
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readOuter, alloc.sync.Arc.as_ref, fp, push1]
          change native.spelling_loop0 middle ev.name_keys parts1 = _
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readInner, alloc.sync.Arc.as_ref, fn, push2]
          change native.spelling_loop0 rootId ev.name_keys parts2 = _
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readRoot]
        unfold native.spelling env.Environment.impl.name_keys
        simp only [bind_ok, readKeys, Aeneas.Std.uncurry_apply_pair]
        have len : alloc.vec.Vec.len parts2 = 2#usize := by apply UScalar.eq_of_val_eq; rfl
        have one : Usize.wrapping_sub 2#usize 1#usize = 1#usize := by
          apply UScalar.eq_of_val_eq; exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by decide)
        have zero : Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
          apply UScalar.eq_of_val_eq; exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by decide)
        have gt2 : (2#usize : Usize) > 0#usize := by scalar_tac
        have gt1 : (1#usize : Usize) > 0#usize := by scalar_tac
        have ngt0 : ¬ (0#usize : Usize) > 0#usize := by scalar_tac
        have read1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts2 1#usize =
            .ok (false, base) := by rfl
        have read0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts2 0#usize =
            .ok (false, label) := by rfl
        have noPrivate : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq base (toStr "_private") = .ok false := by
          unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq alloc.string.String.Insts.CoreCmpPartialEqStr.eq
          rw [strOfString_stringOfStr (stringOfBytes baseBytes), bind_ok]
          have named : basePart = toStr base :=
            strOfString_eq_toStr (strOfString_stringOfStr (stringOfBytes baseBytes))
              fits |>.2 rfl
          rw [named]
          have different : toStr base ≠ toStr "_private" := by
            exact fun eq => plain ((toStr_eq_iff fits (lit_fits _ (by decide))).mp eq)
          simp [different]
        simp only [len, gt2, ↓reduceIte, lift, bind_ok, one, read1, Aeneas.Std.uncurry_apply_pair,
          Bool.false_eq_true, noPrivate, alloc.string.String.new]
        rw [native.spelling_loop2]
        simp only [gt2, ↓reduceIte, lift, bind_ok, one, read1, Aeneas.Std.uncurry_apply_pair,
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, strOfString_stringOfStr (stringOfBytes baseBytes),
          alloc.string.String.push_str, stringOfBytes baseBytes, gt1, alloc.string.String.push]
        change native.spelling_loop2 parts2 1#usize (base ++ ".") = _
        rw [native.spelling_loop2]
        simp only [gt1, ↓reduceIte, lift, bind_ok, zero, read0, Aeneas.Std.uncurry_apply_pair,
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, strOfString_stringOfStr (stringOfBytes bytes),
          alloc.string.String.push_str, stringOfBytes bytes, ngt0]
        rw [native.spelling_loop2]
        simp

/-- The two byte selectors are plain names, so their display identifies
the key chain used by the verifier. -/
theorem byteOp_spelling {ev : env.Environment} {n : U32} {op : ByteOp}
    (keys : NameTablesOK ev) (read : byteOpAt ev n = some op) :
    native.spelling ev n = .ok (match op with
      | .size => "ByteArray.size"
      | .getAsNat => "ByteArray.getAsNat!") := by
  unfold byteOpAt at read
  split at read
  · rename_i atName
    cases Option.some.inj read
    have den := display_denotes (sp := `ByteArray.size) keys ((plainName_of (by rfl)).1)
      (by simp) atName (by
        unfold bv
        rw [toStr_ascii (lit_fits _ (by decide)) (by simp)]
        rfl)
    exact spellingTwoStrings (lit_fits _ (by decide)) (by decide) den
  split at read
  · rename_i atName
    cases Option.some.inj read
    have den := display_denotes (sp := `ByteArray.getAsNat!) keys ((plainName_of (by rfl)).1)
      (by simp) atName (by
        unfold bv
        rw [toStr_ascii (lit_fits _ (by decide)) (by simp)]
        rfl)
    exact spellingTwoStrings (lit_fits _ (by decide)) (by decide) den
  cases read

theorem stringOfList_spelling {ev : env.Environment} {n : U32}
    (denotes : NameKeyDenotes (arenaCell ev.name_keys) n `String.ofList) :
    native.spelling ev n = .ok "String.ofList" :=
  spellingTwoStrings (lit_fits _ (by decide)) (by decide) denotes

end Layered.Stateful.Native
