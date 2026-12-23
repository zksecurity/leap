module

public import LeapRefinement.Image.DeclRecord

/-!
# Reading a finished stream back by section

A stream the writer finishes (`streamOf`) holds section `j` at offset `natOff secs j` in its
directory (`streamDir`). A section written as little-endian `u32` words reads back word by word
(`u32At_sec`, `u32Slice_sec`), a byte section reads back as its bytes (`bytesAt_sec`), and a stream
whose `WORDS` and `BYTES` sections are a pool's reads back that pool (`stream_poolReads`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

theorem leNat_eq_bytesAt (b : ByteArray) (off len : Nat) :
    leNat b off len = (bytesAt b off len).map fun bs => bs.foldr (fun x acc => x.toNat + 256 * acc) 0 := by
  unfold leNat bytesAt
  split <;> simp [List.foldr_map]

theorem foldr_u8s (X : List U8) :
    (u8s X).foldr (fun x acc => x.toNat + 256 * acc) 0 = leValue (X.map U8.bv) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [u8s, List.map_cons, List.foldr_cons, leValue] at ih ⊢
    rw [ih]
    have hx : x.val < 256 := x.bv.isLt
    congr 1
    simp [Nat.mod_eq_of_lt hx]

theorem leNat_mid (A X B : List U8) (hmax : (A ++ X ++ B).length ≤ Usize.max) :
    leNat (bytesOfL (A ++ X ++ B)) A.length X.length = some (leValue (X.map U8.bv)) := by
  rw [leNat_eq_bytesAt, bytes_in A X B hmax, Option.map_some, foldr_u8s]

theorem u32_le_value (w : U32) : leValue ((core.num.U32.to_le_bytes w).val.map U8.bv) = w.val := by
  have h : (core.num.U32.to_le_bytes w).val.map U8.bv = w.bv.toLEBytes := by
    simp [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
  rw [h, leValue_toLEBytes _ _ (by rfl)]
  rfl

theorem leBytes32_length (l : List U32) : (leBytes32 l).length = 4 * l.length := by
  induction l with
  | nil => simp [leBytes32]
  | cons x xs ih =>
    simp only [leBytes32, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, (core.num.U32.to_le_bytes x).property]
    simp; omega

theorem leBytes32_split (ws : List U32) (j : Nat) (hj : j < ws.length) :
    leBytes32 ws = leBytes32 (ws.take j) ++ (core.num.U32.to_le_bytes ws[j]).val ++ leBytes32 (ws.drop (j + 1)) := by
  have e : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j ws, List.drop_eq_getElem_cons hj]
  conv_lhs => rw [e]
  simp only [leBytes32, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem leBytes32_append (a b : List U32) : leBytes32 (a ++ b) = leBytes32 a ++ leBytes32 b := by
  simp [leBytes32]

/-- The `j`-th word of a little-endian `u32` sequence, read back. -/
theorem word32_in (A B : List U8) (ws : List U32) (j : Nat) (hj : j < ws.length)
    (hmax : (A ++ leBytes32 ws ++ B).length ≤ Usize.max) :
    leNat (bytesOfL (A ++ leBytes32 ws ++ B)) (A.length + 4 * j) 4 = some ws[j].val := by
  have e : A ++ leBytes32 ws ++ B =
      (A ++ leBytes32 (ws.take j)) ++ (core.num.U32.to_le_bytes ws[j]).val ++ (leBytes32 (ws.drop (j + 1)) ++ B) := by
    rw [leBytes32_split ws j hj]; simp [List.append_assoc]
  have hl : (A ++ leBytes32 (ws.take j)).length = A.length + 4 * j := by
    rw [List.length_append, leBytes32_length, List.length_take, Nat.min_eq_left (by omega)]
  have h4 : (core.num.U32.to_le_bytes ws[j]).val.length = 4 := (core.num.U32.to_le_bytes ws[j]).property
  have hm := leNat_mid (A ++ leBytes32 (ws.take j)) (core.num.U32.to_le_bytes ws[j]).val
    (leBytes32 (ws.drop (j + 1)) ++ B) (e ▸ hmax)
  rw [h4, u32_le_value, hl] at hm
  rw [e]
  exact hm

/-- Bytes `[o, o + n)` of a middle chunk, read back. -/
theorem bytes_sub (A X B : List U8) (o n : Nat) (h : o + n ≤ X.length)
    (hmax : (A ++ X ++ B).length ≤ Usize.max) :
    bytesAt (bytesOfL (A ++ X ++ B)) (A.length + o) n = some (u8s ((X.drop o).take n)) := by
  have e : A ++ X ++ B = (A ++ X.take o) ++ (X.drop o).take n ++ ((X.drop o).drop n ++ B) := by
    rw [List.append_assoc (A ++ X.take o), ← List.append_assoc ((X.drop o).take n), List.take_append_drop,
      List.append_assoc A, List.append_assoc A (List.take o X), ← List.append_assoc (List.take o X),
      List.take_append_drop]
  have hl : (A ++ X.take o).length = A.length + o := by simp; omega
  have hn : ((X.drop o).take n).length = n := by simp; omega
  have hb := bytes_in (A ++ X.take o) ((X.drop o).take n) ((X.drop o).drop n ++ B) (e ▸ hmax)
  rw [hn, hl] at hb
  rw [e]
  exact hb

/-- Section `j` of a finished stream, between its prefix and the rest. -/
theorem stream_split (fp : U64) (source : U64 × U64) (c : U64) (secs : List (List U8))
    (h21 : secs.length = 21) (j : Nat) (hj : j < 21) :
    ∃ A B, streamOf fp source c secs = A ++ secs[j] ++ B ∧ A.length = natOff secs j := by
  have hj' : j < secs.length := by omega
  have e : secs = secs.take j ++ secs[j] :: secs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j secs, List.drop_eq_getElem_cons hj']
  refine ⟨headerBytes fp source c (secLens secs) ++ ((secs.take j).map padTo8).flatten,
    List.replicate ((8 - secs[j].length % 8) % 8) 0#u8 ++ ((secs.drop (j + 1)).map padTo8).flatten, ?_, ?_⟩
  · have e2 : secs.map padTo8 = (secs.map padTo8).take j ++ padTo8 secs[j] :: (secs.map padTo8).drop (j + 1) := by
      have hj2 : j < (secs.map padTo8).length := by simp; omega
      conv_lhs => rw [← List.take_append_drop j (secs.map padTo8), List.drop_eq_getElem_cons hj2]
      simp
    unfold streamOf writerBody
    rw [e2]
    simp [padTo8, List.append_assoc]
  · rw [List.length_append, headerBytes_length _ _ _ _ (by simp [secLens, h21]), natOff]

theorem streamDir_lo (c : Nat) (secs : List (List U8)) (id : Nat) (h1 : 1 ≤ id) (h21 : id ≤ 21) :
    (streamDir c secs).lo id = natOff secs (id - 1) := by
  simp [Directory.lo, Directory.rangeOf, streamDir, List.getD,
    show id - 1 < 21 by omega]

theorem streamDir_count (c : Nat) (secs : List (List U8)) (id : Nat) (h1 : 1 ≤ id) (h21 : id ≤ 21) :
    (streamDir c secs).countOf id = (secs.getD (id - 1) List.nil).length / widths.getD (id - 1) 0 := by
  simp [Directory.countOf, streamDir, List.getD,
    show id - 1 < 21 by omega]

theorem streamDir_hi (c : Nat) (secs : List (List U8)) (id : Nat) (h1 : 1 ≤ id) (h21 : id ≤ 21)
    (hdiv : (secs.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0) :
    (streamDir c secs).hi id = natOff secs (id - 1) + (secs.getD (id - 1) List.nil).length := by
  have hlo : (streamDir c secs).offsets.getD (id - 1) 0 = natOff secs (id - 1) := by
    simp [streamDir, List.getD, show id - 1 < 21 by omega]
  simp only [Directory.hi, Directory.rangeOf]
  rw [hlo, streamDir_count c secs id h1 h21, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)]


section sections
variable {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}

/-- A `u32` section of a finished stream reads back word by word. -/
theorem u32At_sec (h21 : secs.length = 21) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (h1 : 1 ≤ id) (hid : id ≤ 21) {ws : List U32} (hsec : secs.getD (id - 1) List.nil = leBytes32 ws)
    (hdiv : (leBytes32 ws).length % widths.getD (id - 1) 0 = 0) {j : Nat} (hj : j < ws.length) :
    u32At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id j = some ws[j].val := by
  unfold u32At wordAt
  rw [streamDir_lo _ _ _ h1 hid, streamDir_hi _ _ _ h1 hid (by rw [hsec]; exact hdiv), hsec, leBytes32_length,
    ite_eq_left (by omega)]
  obtain ⟨A, B, hst, hA⟩ := stream_split fp source c secs h21 (id - 1) (by omega)
  have hget : secs[id - 1]'(by omega) = leBytes32 ws := by
    rw [← hsec]; simp [List.getD, List.getElem?_eq_getElem (show id - 1 < secs.length by omega)]
  rw [hget] at hst
  rw [hst] at hmax ⊢
  rw [← hA]
  exact word32_in A B ws j hj hmax

theorem u32Slice_sec (h21 : secs.length = 21) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (h1 : 1 ≤ id) (hid : id ≤ 21) {ws : List U32} (hsec : secs.getD (id - 1) List.nil = leBytes32 ws)
    (hdiv : (leBytes32 ws).length % widths.getD (id - 1) 0 = 0) {st n : Nat} (hn : st + n ≤ ws.length) :
    u32Slice (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id st n =
      some (wordsN ((ws.drop st).take n)) := by
  unfold u32Slice
  rw [streamDir_lo _ _ _ h1 hid, streamDir_hi _ _ _ h1 hid (by rw [hsec]; exact hdiv), hsec, leBytes32_length,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega), ite_eq_left hn]
  rw [record_mapM_some (f := fun k => (ws.getD (st + k) 0#u32).val)]
  · congr 1
    apply List.ext_getElem (by simp [wordsN]; omega)
    intro k h1' h2'
    simp only [List.length_map, List.length_range] at h1'
    simp [wordsN, List.getD, List.getElem?_eq_getElem (show st + k < ws.length by omega)]
  · intro k hk
    have hk' : st + k < ws.length := by simp at hk; omega
    rw [u32At_sec h21 hmax h1 hid hsec hdiv hk']
    simp [List.getD, List.getElem?_eq_getElem hk']

/-- A byte section of a finished stream reads back as its bytes. -/
theorem bytesAt_sec (h21 : secs.length = 21) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (hid : id - 1 < 21) {X : List U8} (hsec : secs.getD (id - 1) List.nil = X) {o n : Nat}
    (h : o + n ≤ X.length) :
    bytesAt (bytesOfL (streamOf fp source c secs)) (natOff secs (id - 1) + o) n =
      some (u8s ((X.drop o).take n)) := by
  obtain ⟨A, B, hst, hA⟩ := stream_split fp source c secs h21 (id - 1) hid
  have hget : secs[id - 1]'(by omega) = X := by
    rw [← hsec]; simp [List.getD, List.getElem?_eq_getElem (show id - 1 < secs.length by omega)]
  rw [hget] at hst
  rw [hst] at hmax ⊢
  rw [← hA]
  exact bytes_sub A X B o n h hmax

/-- A stream whose `WORDS` and `BYTES` sections hold a pool's words and bytes reads back that pool. -/
theorem stream_poolReads (h21 : secs.length = 21) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {Wl : List U32} {Bl : List U8} (hW : secs.getD (WORDS - 1) List.nil = leBytes32 Wl)
    (hB : secs.getD (BYTES - 1) List.nil = Bl) :
    PoolReads (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) (wordsN Wl) (bytesN Bl) := by
  have hdivW : (leBytes32 Wl).length % widths.getD (WORDS - 1) 0 = 0 := by
    rw [leBytes32_length]; simp [WORDS, widths]
  constructor
  · intro off len hl
    unfold poolWords
    rw [u32Slice_sec h21 hmax (by decide) (by decide) hW hdivW (by simpa [wordsN] using hl)]
    simp [wordsN, List.map_drop, List.map_take]
  · intro lo hi len hl
    unfold poolBytes
    have hdivB : (secs.getD (BYTES - 1) List.nil).length % widths.getD (BYTES - 1) 0 = 0 := by
      simp [BYTES, widths, Nat.mod_one]
    have hlen : (bytesN Bl).length = Bl.length := by simp [bytesN]
    rw [streamDir_lo _ _ _ (by decide) (by decide), streamDir_hi _ _ _ (by decide) (by decide) hdivB, hB,
      ite_eq_left (by omega)]
    rw [bytesAt_sec h21 hmax (by decide) hB (by omega)]
    simp [u8s, bytesN, List.map_drop, List.map_take]

end sections

end Leap.Image
