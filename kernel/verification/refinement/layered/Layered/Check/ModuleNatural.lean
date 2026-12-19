import Layered.Check.ModuleWriterFields
import LeapRefinement.Models.Host

/-! # Natural-number limbs in a section -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_index_val vec_push_val usize_wrapping_succ_val uscalar_wrapping_sub_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev NatRead :=
  (core.result.Result num_bigint.biguint.BigUint (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader) ⊕
    (num_bigint.biguint.BigUint × parse.artifact.wire.Reader)

private theorem read_nat_loop_fields (count : Usize) :
    ∀ (start : parse.artifact.wire.Reader) (words : alloc.vec.Vec U32) (i : Usize) (out : NatRead),
      i.val ≤ count.val → words.val.length = i.val →
      parse.artifact.arena.read_nat_loop start count words i = Result.ok out →
      match out with
      | .inl (verdict, _) => ∃ err, verdict = .Err err
      | .inr (value, tail) => ∃ (suffix : List U32) (complete : alloc.vec.Vec U32),
          reads (readMany (count.val - i.val) readU32) (remainingBytes start) (suffix.map UScalar.val)
            (remainingBytes tail) ∧
          complete.val = words.val ++ suffix ∧
          complete.val.getLast?.all (· != 0#u32) ∧ num_bigint.biguint.BigUint.new complete = Result.ok value := by
  partial_induct parse.artifact.arena.read_nat_loop
  intro loop ih start words i out hi hLen call
  dsimp only at call
  obtain ⟨step, branch, finish⟩ := bind_eq_ok call
  by_cases more : i < count
  · rw [ite_eq_left more] at branch
    obtain ⟨⟨field, next⟩, hField, branch⟩ := bind_eq_ok branch
    cases field with
    | Err err =>
      cases Result.ok_injective branch
      cases Result.ok_injective finish
      exact ⟨err, rfl⟩
    | Ok word =>
      obtain ⟨words', pushed, branch⟩ := bind_eq_ok branch
      simp only [lift, bind_ok] at branch
      cases Result.ok_injective branch
      let j := i.wrapping_add 1#usize
      have valNext : j.val = i.val + 1 := usize_wrapping_succ_val i more (by scalar_tac)
      have hi' : j.val ≤ count.val := by rw [valNext]; scalar_tac
      have hLen' : words'.val.length = j.val := by simp [vec_push_val pushed, hLen, valNext]
      have nextStep := ih next words' j out hi' hLen' finish
      cases out with
      | inl verdict => exact nextStep
      | inr out =>
        obtain ⟨value, tail⟩ := out
        obtain ⟨suffix, complete, parsed, stored, canonical, constructed⟩ := nextStep
        refine ⟨word :: suffix, complete, ?_, ?_, canonical, constructed⟩
        · have delta : count.val - i.val = count.val - j.val + 1 := by rw [valNext]; scalar_tac
          have readWord := reader_u32_fields hField
          unfold reads at readWord parsed ⊢
          rw [delta]
          simp only [readMany, Bind.bind, StateT.bind, readWord, parsed, Option.bind_some,
            List.map_cons, Pure.pure, StateT.pure]
        · rw [stored, vec_push_val pushed, List.append_assoc]
          rfl
  · have done : i.val = count.val := by scalar_tac
    have noRest : count.val - i.val = 0 := by omega
    rw [ite_eq_right more] at branch
    obtain ⟨checked, check, make⟩ := bind_eq_ok branch
    have verified : match checked with
        | .inl _ => words.val.getLast?.all (· != 0#u32) = true
        | .inr (verdict, _) => ∃ err, verdict = .Err err := by
      by_cases zero : count = 0#usize
      · have falseTest : (count != 0#usize) = false := by simp [zero]
        rw [falseTest, ite_eq_right (by decide : ¬ false = true)] at check
        cases Result.ok_injective check
        have empty : words.val = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [hLen, done, zero]
          rfl
        simp [empty]
      · have trueTest : (count != 0#usize) = true := by simpa using zero
        rw [trueTest, ite_eq_left rfl] at check
        simp only [lift, bind_ok] at check
        obtain ⟨last, hLast, check⟩ := bind_eq_ok check
        by_cases lastZero : last = 0#u32
        · rw [ite_eq_left lastZero] at check
          obtain ⟨err, _, check⟩ := bind_eq_ok check
          cases Result.ok_injective check
          exact ⟨err, rfl⟩
        · rw [ite_eq_right lastZero] at check
          cases Result.ok_injective check
          obtain ⟨bound, hCell⟩ := vec_index_val hLast
          have indexVal : (count.wrapping_sub 1#usize).val = count.val - 1 := by
            apply uscalar_wrapping_sub_val
            scalar_tac
          have lastCell : words.val.getLast? = some last := by
            rw [List.getLast?_eq_getElem?, hLen, done, ← indexVal, List.getElem?_eq_getElem bound, hCell]
          simp [lastCell, lastZero]
    cases checked with
    | inl _ =>
      obtain ⟨value, constructed, make⟩ := bind_eq_ok make
      cases Result.ok_injective make
      cases Result.ok_injective finish
      exact ⟨[], words, by simp [noRest, reads, readMany, Pure.pure, StateT.pure],
        by simp, verified, constructed⟩
    | inr verdict =>
      cases Result.ok_injective make
      cases Result.ok_injective finish
      exact verified

/-- The natural reader reads the exact canonical limb list and constructs the
returned big integer from that list. -/
theorem reader_nat_fields {r r' : parse.artifact.wire.Reader} {value : num_bigint.biguint.BigUint}
    (h : parse.artifact.arena.read_nat r = Result.ok (.Ok value, r')) :
    ∃ words : alloc.vec.Vec U32, reads readBig (remainingBytes r) (words.val.map UScalar.val) (remainingBytes r') ∧
      num_bigint.biguint.BigUint.new words = Result.ok value := by
  unfold parse.artifact.arena.read_nat at h
  obtain ⟨⟨result, tail⟩, hCount, h⟩ := bind_eq_ok h
  cases result with
  | Err _ => cases Result.ok_injective h
  | Ok count =>
    obtain ⟨out, hLoop, h⟩ := bind_eq_ok h
    have parsedLoop := read_nat_loop_fields count tail (alloc.vec.Vec.new U32) 0#usize out
      (by scalar_tac) (by rfl) hLoop
    cases out with
    | inl out =>
      obtain ⟨err, errAt⟩ := parsedLoop
      rw [Result.ok_injective h] at errAt
      cases errAt
    | inr out =>
      obtain ⟨found, final⟩ := out
      obtain ⟨rfl, rfl⟩ := by simpa only [core.result.Result.Ok.injEq, Prod.mk.injEq] using Result.ok_injective h
      obtain ⟨words, complete, parsed, stored, lastWord, constructed⟩ := parsedLoop
      have limbs : complete.val = words := by simpa [alloc.vec.Vec.new] using stored
      have canonical : (complete.val.map UScalar.val).getLast?.all (· != 0) := by
        rw [List.getLast?_map]
        cases terminal : complete.val.getLast? with
        | none => rfl
        | some last =>
          have nonzero : last ≠ 0#u32 := by simpa [terminal] using lastWord
          simp only [Option.map_some, Option.all_some, bne_iff_ne]
          intro hZero
          exact nonzero (UScalar.eq_of_val_eq hZero)
      have countRead := reader_count_fields (by decide : 0 < (4#usize).val) hCount
      refine ⟨complete, ?_, constructed⟩
      have body : reads (readMany count.val readU32) (remainingBytes tail)
          (complete.val.map UScalar.val) (remainingBytes final) := by
        have zeroVal : (0#usize).val = 0 := rfl
        simpa only [zeroVal, Nat.sub_zero, limbs] using parsed
      change readCount 4 (remainingBytes r) = some (count.val, remainingBytes tail) at countRead
      unfold reads at body ⊢
      simp only [readBig, readVec, Bind.bind, StateT.bind, countRead, body, Option.bind_some,
        guard, canonical, ↓reduceIte, Pure.pure, StateT.pure]

def wordBytes (words : List U32) : List U8 :=
  words.flatMap fun word => (core.num.U32.to_le_bytes word).val

private theorem wordBytes_length (words : List U32) :
    (wordBytes words).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    change ((core.num.U32.to_le_bytes word).val ++ wordBytes rest).length = _
    rw [List.length_append, ih, (core.num.U32.to_le_bytes word).property]
    change 4 + 4 * rest.length = 4 * (rest.length + 1)
    omega

private theorem write_nat_words (words : alloc.vec.Vec U32) :
    ∀ before after (index : Usize),
      parse.artifact.arena.write_nat_loop before words index = Result.ok after →
      after.bytes.val = before.bytes.val ++ wordBytes (words.val.drop index.val) ∧
        ∀ tail, reads (readMany (words.val.drop index.val).length readU32)
          ((wordBytes (words.val.drop index.val)).map (fun b => UInt8.ofNat b.val) ++ tail)
          ((words.val.drop index.val).map UScalar.val) tail := by
  intro before after index
  generalize measure : words.val.length - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing before after index with
  | ind remaining ih =>
    intro call
    rw [parse.artifact.arena.write_nat_loop] at call
    split at call
    · rename_i more
      obtain ⟨word, selected, call⟩ := bind_eq_ok call
      obtain ⟨middle, written, call⟩ := bind_eq_ok call
      simp only [lift, bind_ok] at call
      let next := index.wrapping_add 1#usize
      have bound : index.val < words.val.length := by
        change index.val < (alloc.vec.Vec.len words).val at more
        simpa only [alloc.vec.Vec.len_val] using more
      have max : words.val.length ≤ Usize.max := by scalar_tac
      have nextVal : next.val = index.val + 1 := usize_wrapping_succ_val index bound max
      have shorter : words.val.length - next.val < remaining := by omega
      obtain ⟨suffix, rest⟩ := ih _ shorter middle after next rfl call
      rw [alloc.vec.Vec.index_slice_index] at selected
      obtain ⟨bound', selected⟩ := vec_index_val selected
      have head : words.val.drop index.val = word :: words.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons bound', ← selected]
      rw [nextVal] at suffix rest
      rw [head]
      refine ⟨?_, ?_⟩
      · rw [suffix, write_u32_bytes written]
        exact List.append_assoc _ _ _
      · intro tail
        let limbs := (wordBytes (words.val.drop (index.val + 1))).map (fun b => UInt8.ofNat b.val)
        have readThis := writer_u32_fields written (limbs ++ tail)
        have readRest := rest tail
        simp only [writerBytes, write_u32_bytes written, List.map_append, List.drop_left] at readThis
        simp only [reads, limbs, wordBytes] at readThis readRest
        simp only [reads, wordBytes, List.flatMap_cons, List.map_append, List.length_cons, readMany,
          List.map_cons, Bind.bind, StateT.bind, List.append_assoc, readThis, readRest,
          Option.bind_some, Pure.pure, StateT.pure]
    · rename_i stop
      cases Result.ok_injective call
      have skipped : words.val.length ≤ index.val := by
        have bound := le_of_not_gt stop
        change (alloc.vec.Vec.len words).val ≤ index.val at bound
        simpa only [alloc.vec.Vec.len_val] using bound
      rw [List.drop_eq_nil_iff.mpr skipped]
      exact ⟨by simp [wordBytes], fun _ => rfl⟩

private theorem digits_high_word (n : Nat) :
    ∀ word, (num_bigint.biguint.BigUint.digits n).getLast? = some word → word ≠ 0#u32 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro word entry
    by_cases zero : n = 0
    · subst n
      simp at entry
    · rw [num_bigint.biguint.BigUint.digits, dite_eq_right zero] at entry
      by_cases empty : num_bigint.biguint.BigUint.digits (n / 4294967296) = []
      · have quotient := num_bigint.biguint.BigUint.digitsValue_digits (n / 4294967296)
        rw [empty, num_bigint.biguint.BigUint.digitsValue_nil] at quotient
        rw [empty, List.getLast?_singleton] at entry
        intro zeroWord
        have low := congrArg (fun w : U32 => w.val) ((Option.some.inj entry).trans zeroWord)
        have reconstruct := Nat.mod_add_div n 4294967296
        rw [U32.ofNatCore_val_eq] at low
        change n % 4294967296 = 0 at low
        omega
      · rw [List.getLast?_cons_of_ne_nil empty] at entry
        exact ih (n / 4294967296) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide))
          word entry

/-- A natural literal appends a count and the canonical little-endian words. -/
theorem write_nat_fields {before after : parse.artifact.wire.Writer}
    {value : num_bigint.biguint.BigUint}
    (written : parse.artifact.arena.write_nat before value = Result.ok (.Ok (), after)) :
    ∃ words middle,
      num_bigint.biguint.BigUint.to_u32_digits value = Result.ok words ∧
      before.count words.len = Result.ok (.Ok (), middle) ∧
      after.bytes.val = middle.bytes.val ++ wordBytes words.val ∧
      ∀ tail, reads (readMany words.val.length readU32)
        ((wordBytes words.val).map (fun b => UInt8.ofNat b.val) ++ tail) (words.val.map UScalar.val) tail := by
  unfold parse.artifact.arena.write_nat at written
  obtain ⟨words, digits, written⟩ := bind_eq_ok written
  obtain ⟨⟨status, middle⟩, count, written⟩ := bind_eq_ok written
  cases status with
  | Err error => cases congrArg Prod.fst (Result.ok_injective written)
  | Ok accepted =>
    cases accepted
    obtain ⟨finished, wroteWords, written⟩ := bind_eq_ok written
    have same : finished = after := congrArg Prod.snd (Result.ok_injective written)
    subst finished
    obtain ⟨bytes, decode⟩ := write_nat_words words middle after 0#usize wroteWords
    exact ⟨words, middle, digits, count, by simpa using bytes, by simpa using decode⟩

/-- The emitted natural reads back as its exact canonical little-endian limbs. -/
theorem write_nat_decoded {before after : parse.artifact.wire.Writer}
    {value : num_bigint.biguint.BigUint}
    (call : parse.artifact.arena.write_nat before value = Result.ok (.Ok (), after)) :
    ∃ words : List U32, words = num_bigint.biguint.BigUint.digits value.val ∧
      FieldOutput before after readBig (words.map UScalar.val) := by
  obtain ⟨words, middle, digits, count, appended, readback⟩ := write_nat_fields call
  have digitsAt : words.val = num_bigint.biguint.BigUint.digits value.val := by
    rw [num_bigint.biguint.BigUint.to_u32_digits_spec] at digits
    split at digits
    · cases Result.ok_injective digits
      exact alloc.vec.Vec.from_val _ _
    · simp at digits
  have canonical : (words.val.map UScalar.val).getLast?.all (· != 0) := by
    rw [digitsAt, List.getLast?_map]
    cases lastAt : (num_bigint.biguint.BigUint.digits value.val).getLast? with
    | none => rfl
    | some last =>
      simp only [Option.map_some, Option.all_some, bne_iff_ne]
      intro zero
      exact digits_high_word value.val last lastAt (UScalar.eq_of_val_eq zero)
  have readVecOutput : FieldOutput before after (readVec 4 readU32) (words.val.map UScalar.val) := by
    apply counted_output (field := fun n => readMany n readU32)
      (emitted := (wordBytes words.val).map (fun b => UInt8.ofNat b.val)) (by decide) count
    · simp only [List.length_map, wordBytes_length, alloc.vec.Vec.len_val, Nat.mul_comm, Nat.le_refl]
    · simp only [writerBytes, appended, List.map_append]
    · simpa only [alloc.vec.Vec.len_val] using readback
  refine ⟨words.val, digitsAt, ?_⟩
  unfold readBig
  apply FieldOutput.bind readVecOutput
  simp only [guard, canonical, ↓reduceIte, pure_bind]
  exact FieldOutput.pure _

end Layered.Check.ModuleCodec
