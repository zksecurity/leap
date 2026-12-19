module

public import LeapRefinement.Image.DecodeAgrees

/-!
# The flat writer's stream

`flat::writer::Writer` streams a base into any sink with `Write` and `Seek`: 728 zero bytes for
the header, then the sections in order, each padded to eight bytes, then the header over the
zeros. It touches the sink only through the trait dictionaries.

`FileSink` is a positioned byte file, and `SinkFollows` the premise that a sink's successful
`write_all`, `seek`, `stream_position` and `flush` calls act on an abstraction of its state as on
that file. `WriterAt` is the writer's state: the sink holds the zero header and the ended sections
padded, then the open section, with the cursor at the end.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

/-- A positioned byte file: its contents and its cursor. -/
structure FileSink where
  bytes : List U8
  pos : Nat

/-- A write at the cursor: an empty write changes nothing; otherwise a hole before the cursor is
filled with zeros, the written bytes overwrite those at the cursor, the rest is kept, and the
cursor moves past the written bytes. -/
def FileSink.put (f : FileSink) (s : List U8) : FileSink :=
  if s = [] then f
  else ⟨f.bytes.take f.pos ++ List.replicate (f.pos - f.bytes.length) 0#u8 ++ s ++
      f.bytes.drop (f.pos + s.length), f.pos + s.length⟩

/-- The position a seek moves to: a representable nonnegative offset from the start, the end or
the cursor. -/
def FileSink.seekPos (f : FileSink) : Kernel.core.io.seek.SeekFrom → Option Nat
  | .Start k => some k.val
  | .End k =>
    let n : Int := f.bytes.length + k.val
    if 0 ≤ n ∧ n < 2 ^ 64 then some n.toNat else none
  | .Current k =>
    let n : Int := f.pos + k.val
    if 0 ≤ n ∧ n < 2 ^ 64 then some n.toNat else none

/-- A sink whose successful `write_all`, `seek`, `stream_position` and `flush` calls, the four the
writer makes, act on `abs` of its state as on a positioned byte file. For a buffered sink `abs` is
the logical contents with the buffer applied: the underlying file holds them in a state after a
flush, and the writer's last call is a flush. It leaves unrelated error returns, the sink's own
partial writes inside `write_all`, other writers to the same file (the staging ownership premise)
and durability. -/
structure SinkFollows {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W)
    (abs : W → FileSink) : Prop where
  write_all : ∀ w s w', wi.write_all w s = Result.ok (.Ok (), w') → abs w' = (abs w).put s.val
  flush : ∀ w w', wi.flush w = Result.ok (.Ok (), w') → abs w' = abs w
  seek : ∀ w p n w', si.seek' w p = Result.ok (.Ok n, w') →
    (abs w).seekPos p = some n.val ∧ abs w' = { abs w with pos := n.val }
  stream_position : ∀ w n w', si.stream_position w = Result.ok (.Ok n, w') →
    n.val = (abs w).pos ∧ abs w' = abs w

/-- A positioned byte file as a sink: the writer's four calls act on it directly, and a seek to a
position the file cannot have fails. -/
def fileWrite : Kernel.core.io.write.Write FileSink where
  write' := fun f s => Result.ok (.Ok (Slice.len s), f.put s.val)
  flush := fun f => Result.ok (.Ok (), f)
  write_all := fun f s => Result.ok (.Ok (), f.put s.val)

def fileSeek : Kernel.core.io.seek.Seek FileSink where
  seek' := fun f p => match f.seekPos p with
    | some n => if n < 2 ^ 64 then Result.ok (.Ok ⟨BitVec.ofNat 64 n⟩, { f with pos := n }) else Result.fail .panic
    | none => Result.fail .panic
  stream_position := fun f =>
    if f.pos < 2 ^ 64 then Result.ok (.Ok ⟨BitVec.ofNat 64 f.pos⟩, f) else Result.fail .panic

/-- The four clauses of `SinkFollows` hold together: of the file sink itself. -/
theorem fileSink_follows : SinkFollows fileWrite fileSeek id where
  write_all := fun w s w' h => by
    simp only [fileWrite] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    exact this.2.symm
  flush := fun w w' h => by
    simp only [fileWrite] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    exact this.2.symm
  seek := fun w p n w' h => by
    simp only [fileSeek] at h
    split at h
    · rename_i m hm
      split at h
      · rename_i hlt
        have := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
        obtain ⟨hn, hw⟩ := this
        subst hn hw
        have hv : (UScalar.mk (BitVec.ofNat 64 m) : U64).val = m := by
          change (BitVec.ofNat 64 m).toNat = m
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
        exact ⟨by rw [hv]; exact hm, by rw [hv]; rfl⟩
      · exact absurd h (by intro h'; simp at h')
    · exact absurd h (by intro h'; simp at h')
  stream_position := fun w n w' h => by
    simp only [fileSeek] at h
    split at h
    · rename_i hlt
      have := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
      obtain ⟨hn, hw⟩ := this
      subst hn hw
      refine ⟨?_, rfl⟩
      change (BitVec.ofNat 64 w.pos).toNat = w.pos
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
    · exact absurd h (by intro h'; simp at h')

/-- A section padded to eight bytes, as `end_section` closes it. -/
def padTo8 (s : List U8) : List U8 := s ++ List.replicate ((8 - s.length % 8) % 8) 0#u8

/-- The bytes after the header: the ended sections padded, then the open one. -/
def writerBody (done : List (List U8)) (cur : List U8) : List U8 := (done.map padTo8).flatten ++ cur

/-- The length a section's counter holds: its byte count, wrapped as `u64` arithmetic wraps. -/
def lenOf (done : List (List U8)) (cur : List U8) (i : Nat) : Nat :=
  (if h : i < done.length then done[i].length else if i = done.length then cur.length else 0) % 2 ^ 64

/-- The zero bytes reserved for the header. -/
def zeroHeader : List U8 := (Array.to_slice (Array.repeat 728#usize 0#u8)).val

theorem zeroHeader_length : zeroHeader.length = 728 := by
  rw [zeroHeader, Array.val_to_slice, (Array.repeat 728#usize 0#u8).property]
  rfl

/-- The state of a writer whose sections `done` have ended and whose open section holds `cur`. -/
structure WriterAt {W : Type} (abs : W → FileSink) (x : Kernel.flat.writer.Writer W)
    (done : List (List U8)) (cur : List U8) : Prop where
  current : x.current.val = done.length + 1
  le : done.length ≤ 20
  closed : done.length = 20 → cur = []
  file : abs x.w = ⟨zeroHeader ++ writerBody done cur, 728 + (writerBody done cur).length⟩
  lens : ∀ i, i < 20 → (x.lens.val.getD i 0#u64).val = lenOf done cur i
  integral : ∀ i (h : i < done.length), (done[i].length % 2 ^ 64) % widths.getD i 0 = 0

theorem put_nil (f : FileSink) : f.put [] = f := by simp [FileSink.put]

theorem put_end {f : FileSink} (h : f.pos = f.bytes.length) (s : List U8) :
    f.put s = ⟨f.bytes ++ s, f.pos + s.length⟩ := by
  unfold FileSink.put
  split
  · subst_vars; simp
  · simp [h]

theorem ok_err_ne_ok_ok {T E : Type} {e : E} {x : T} :
    (Result.ok (core.result.Result.Err e) : Result (core.result.Result T E)) ≠ Result.ok (.Ok x) :=
  fun h => nomatch Result.ok_injective h

/-- A refusal `do let e ← flat.bad m; ok (Err e)` does not return `Ok`. -/
theorem bad_ne_ok {T : Type} {m} {x : T} :
    (do let e ← _root_.flat.bad m; Result.ok (core.result.Result.Err e) :
      Result (core.result.Result T core.io.error.Error)) ≠ Result.ok (.Ok x) := by
  intro h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact ok_err_ne_ok_ok h

theorem writer_new {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {w : W} {x : Kernel.flat.writer.Writer W}
    (h : Kernel.flat.writer.Writer.new wi si w = Result.ok (.Ok x)) : WriterAt abs x List.nil List.nil := by
  unfold Kernel.flat.writer.Writer.new at h
  obtain ⟨⟨r, w1⟩, c1, h⟩ := bind_eq_ok h
  rcases r with p | e <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h ok_err_ne_ok_ok
  obtain ⟨hp, hw1⟩ := hs.stream_position _ _ _ c1
  split at h
  · exact absurd h bad_ne_ok
  rename_i hp0
  obtain ⟨⟨r, w2⟩, c2, h⟩ := bind_eq_ok h
  rcases r with n | e <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h ok_err_ne_ok_ok
  obtain ⟨hn, hw2⟩ := hs.seek _ _ _ _ c2
  split at h
  · exact absurd h bad_ne_ok
  rename_i hn0
  obtain ⟨s, hsl, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, w3⟩, c3, h⟩ := bind_eq_ok h
  rcases r with u | e <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h ok_err_ne_ok_ok
  have hw3 := hs.write_all _ _ _ c3
  have hx := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at hx
  subst hx
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hp0 hn0
  subst hp0 hn0
  simp only [lift] at hsl
  have hs' := Result.ok_injective hsl
  subst hs'
  simp only [FileSink.seekPos] at hn
  have hlen : (abs w).bytes.length = 0 := by
    have hz : ((0#u64 : U64).val) = 0 := rfl
    have h0 : ((0#i64 : I64).val) = 0 := rfl
    rw [hz] at hn
    rw [h0, Int.add_zero] at hn
    rw [hw1] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      omega
    · cases hn
  have hnil : (abs w).bytes = [] := List.eq_nil_of_length_eq_zero hlen
  have hrep : ∀ {α : Type} (n : Usize) (a : α), (Array.repeat n a).val = List.replicate n.val a :=
    fun n a => Array.repeat_val n a
  have h728 : (728#usize : Usize).val = 728 := rfl
  refine ⟨rfl, by simp, by simp, ?_, ?_, fun i h => by simp at h⟩
  · have e2 : abs w2 = ⟨[], 0⟩ := by
      rw [hw2, hw1]
      cases hA : abs w
      simp only [hA] at hnil
      subst hnil
      rfl
    have hsv : (Array.to_slice (Array.repeat 728#usize 0#u8)).val = zeroHeader := by rw [zeroHeader]
    have hb : writerBody List.nil List.nil = List.nil := rfl
    rw [hw3, e2, put_end rfl, hsv, hb, List.nil_append, List.append_nil, Nat.zero_add,
      zeroHeader_length]
    rfl
  · intro i hi
    have h20 : (20#usize : Usize).val = 20 := rfl
    change ((Array.repeat 20#usize 0#u64).val.getD i 0#u64).val = lenOf List.nil List.nil i
    rw [hrep, h20, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    unfold lenOf
    simp [hi]

theorem rem_val {ty : UScalarTy} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x % y = Result.ok z) :
    z.val = x.val % y.val := by
  obtain ⟨z', h', p⟩ := spec_eq_ok (UScalar.rem_spec x hy)
  rw [h] at h'
  cases Result.ok_injective h'
  exact p

theorem fail_ne_ok {α : Type} {e : Error} {x : α} : (Result.fail e : Result α) ≠ Result.ok x := by
  intro h; simp at h

theorem lenOf_cur (done : List (List U8)) (cur : List U8) :
    lenOf done cur done.length = cur.length % 2 ^ 64 := by
  simp [lenOf]

theorem writerBody_close (done : List (List U8)) (cur : List U8) :
    writerBody (done ++ [cur]) List.nil = writerBody done cur ++ List.replicate ((8 - cur.length % 8) % 8) 0#u8 := by
  simp [writerBody, padTo8]

theorem usize_wsub (x y : Usize) : Usize.wrapping_sub x y = UScalar.wrapping_sub x y := rfl
theorem usize_wadd (x y : Usize) : Usize.wrapping_add x y = UScalar.wrapping_add x y := rfl
theorem u64_wsub (x y : U64) : U64.wrapping_sub x y = UScalar.wrapping_sub x y := rfl
theorem u64_wadd (x y : U64) : U64.wrapping_add x y = UScalar.wrapping_add x y := rfl

theorem usize_big : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

/-- `current - 1` of a writer within its sections. -/
theorem wsub_one {c : Usize} {n : Nat} (hc : c.val = n + 1) : (Usize.wrapping_sub c 1#usize).val = n := by
  rw [usize_wsub, UScalar.wrapping_sub_val_eq, hc, UScalar.size_def]
  have : (1#usize : Usize).val = 1 := rfl
  rw [this]
  have := c.hBounds
  rw [hc] at this
  have hb := usize_big
  rw [show n + 1 + (2 ^ UScalarTy.Usize.numBits - 1) = n + 2 ^ UScalarTy.Usize.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem wadd_one {c : Usize} {n : Nat} (hc : c.val = n) (hn : n + 1 < 2 ^ 32) :
    (Usize.wrapping_add c 1#usize).val = n + 1 := by
  rw [usize_wadd, UScalar.wrapping_add_val_eq, hc, UScalar.size_def]
  have : (1#usize : Usize).val = 1 := rfl
  rw [this, Nat.mod_eq_of_lt (by have := usize_big; omega)]

theorem widths_pos (i : Nat) (hi : i < 20) : 0 < widths.getD i 0 := by
  revert i; decide

theorem widths_le (i : Nat) (hi : i < 20) : widths.getD i 0 ≤ 32 := by
  revert i; decide

theorem lenOf_close (done : List (List U8)) (cur : List U8) (i : Nat) :
    lenOf (done ++ [cur]) List.nil i = lenOf done cur i := by
  unfold lenOf
  by_cases h1 : i < done.length
  · simp [h1, Nat.lt_succ_of_lt h1, List.getElem_append_left h1]
  · by_cases h2 : i = done.length
    · subst h2; simp
    · have : ¬ i < done.length + 1 := by omega
      simp [h1, h2, this]

theorem slice_replicate {α : Type} (a : α) (n k : Nat) (h : k ≤ n) :
    (List.replicate n a).slice 0 k = List.replicate k a := by
  simp [List.slice, List.take_replicate, Nat.min_eq_left h]

theorem writer_end_section {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x x' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs x done cur) (hlt : done.length < 20)
    (h : Kernel.flat.writer.Writer.end_section wi si x = Result.ok (.Ok (), x')) :
    WriterAt abs x' (done ++ [cur]) List.nil := by
  have hc := hx.current
  unfold Kernel.flat.writer.Writer.end_section at h
  simp only [lift, Std.bind_ok] at h
  have hi := wsub_one hc
  generalize Usize.wrapping_sub x.current 1#usize = iv at h hi
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  rw [arr_index _ _ (by omega)] at hlen
  have hlenv : len.val = cur.length % 2 ^ 64 := by
    have hd : (default : U64) = 0#u64 := rfl
    rw [← Result.ok_injective hlen, List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hi, hd,
      hx.lens _ (by omega), lenOf_cur]
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  rw [arr_index _ _ (by omega)] at hi2
  have hi2v : i2.val = widths.getD done.length 0 := by
    rw [← Result.ok_injective hi2, hi]; exact widths_val _ hlt
  obtain ⟨lv, hlv, h⟩ := bind_eq_ok h
  have hlvv := rem_val (by rw [hi2v]; exact Nat.pos_iff_ne_zero.mp (widths_pos _ hlt)) hlv
  split at h
  · rename_i hz
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3v := rem_val (by decide) hi3
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    have hi5v := rem_val (by decide) hi5
    have h8 : (8#u64 : U64).val = 8 := rfl
    have hpad : i5.val = (8 - cur.length % 8) % 8 := by
      rw [hi5v, u64_wsub, UScalar.wrapping_sub_val_eq, hi3v, hlenv, h8, UScalar.size_def]
      have : (cur.length % 2 ^ 64) % 8 = cur.length % 8 := Nat.mod_mod_of_dvd _ (by decide)
      rw [this, show (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 from rfl]
      have hr : cur.length % 8 < 8 := Nat.mod_lt _ (by decide)
      generalize cur.length % 8 = r at hr ⊢
      have : (8 + (2 ^ 64 - r)) % 2 ^ 64 = 8 - r := by omega
      rw [this]
    have hcast : (UScalar.cast UScalarTy.Usize i5).val = (8 - cur.length % 8) % 8 := by
      rw [UScalar.cast_val_eq, hpad]
      exact Nat.mod_eq_of_lt (by have := usize_big; have : (8 - cur.length % 8) % 8 < 8 := Nat.mod_lt _ (by decide); omega)
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    rw [Array.index_SliceIndexRangeToUsizeSlice] at hsl
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hsl
    have hle : (8 - cur.length % 8) % 8 ≤ 7 := by
      have : (8 - cur.length % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
      omega
    split at hsl
    swap; · exact absurd hsl fail_ne_ok
    have hslv : sl.val = List.replicate ((8 - cur.length % 8) % 8) 0#u8 := by
      rw [← Result.ok_injective hsl, Slice.from_val, Array.val_to_slice, Array.repeat_val, hcast]
      exact slice_replicate _ _ _ (by rw [show (7#usize : Usize).val = 7 from rfl]; exact hle)
    obtain ⟨⟨r, t⟩, cw, h⟩ := bind_eq_ok h
    rcases r with u | e <;> simp only [uncurry_apply_pair] at h
    · have hx' := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at hx'
      subst hx'
      have ht := hs.write_all _ _ _ cw
      rw [hx.file, put_end (by rw [List.length_append, zeroHeader_length]), hslv] at ht
      refine ⟨?_, by simp; omega, fun _ => rfl, ?_, ?_, ?_⟩
      · change (Usize.wrapping_add x.current 1#usize).val = (done ++ [cur]).length + 1
        rw [wadd_one hc (by omega)]; simp
      · change abs t = _
        rw [ht, writerBody_close]
        simp [List.append_assoc, Nat.add_assoc]
      · intro i hi'
        change (x.lens.val.getD i 0#u64).val = _
        rw [hx.lens i hi', lenOf_close]
      · intro i hi'
        by_cases hd : i < done.length
        · rw [List.getElem_append_left hd]; exact hx.integral i hd
        · have hi'' : i = done.length := by simp at hi'; omega
          subst hi''
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
          rw [← hi2v, ← hlenv, ← hlvv, hz]; rfl
    · have hx' := Result.ok_injective h
      simp only [Prod.mk.injEq] at hx'
      exact nomatch hx'.1
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact absurd h fail_ne_ok


/-- The sections after `put` to section `id` opened it: the sections before it ended, those between
the open one and it empty. -/
def openAt (done : List (List U8)) (cur : List U8) (id : Nat) : List (List U8) × List U8 :=
  if done.length + 1 < id then (done ++ [cur] ++ List.replicate (id - done.length - 2) List.nil, List.nil)
  else (done, cur)

theorem openAt_le {done : List (List U8)} {cur : List U8} {id : Nat} (h : id ≤ done.length + 1) :
    openAt done cur id = (done, cur) := by
  simp [openAt]; omega

theorem openAt_step {done : List (List U8)} {cur : List U8} {id : Nat} (h : done.length + 1 < id) :
    openAt (done ++ [cur]) List.nil id = openAt done cur id := by
  unfold openAt
  by_cases h2 : done.length + 2 < id
  · simp only [List.length_append, List.length_singleton, show done.length + 1 + 1 < id by omega,
      ↓reduceIte, h, Prod.mk.injEq, and_true]
    rw [show id - done.length - 2 = (id - (done.length + 1) - 2) + 1 by omega, List.replicate_succ]
    simp
  · have h3 : id = done.length + 2 := by omega
    subst h3
    simp

theorem writer_put_loop {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs) (id : Usize)
    (hid : id.val ≤ 20) :
    ∀ (k : Nat) (x : Kernel.flat.writer.Writer W) s (done : List (List U8)) (cur : List U8),
      id.val - x.current.val = k → WriterAt abs x done cur → done.length + 1 ≤ id.val →
      Kernel.flat.writer.Writer.put_loop wi si x id = Result.ok s →
      match s with
      | .inl p => ∃ e, p.1 = .Err e
      | .inr y => WriterAt abs y (openAt done cur id.val).1 (openAt done cur id.val).2 := by
  intro k
  induction k with
  | zero =>
    intro x s done cur hk hx hle h
    rw [Kernel.flat.writer.Writer.put_loop.eq_def] at h
    have hc := hx.current
    have hnot : ¬ x.current < id := by
      intro hlt; have : x.current.val < id.val := hlt; omega
    simp only [hnot, ↓reduceIte] at h
    cases Result.ok_injective h
    rw [openAt_le (by omega)]
    exact hx
  | succ k ih =>
    intro x s done cur hk hx hle h
    rw [Kernel.flat.writer.Writer.put_loop.eq_def] at h
    have hc := hx.current
    have hlt : x.current < id := by
      change x.current.val < id.val; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨⟨r, x1⟩, c1, h⟩ := bind_eq_ok h
    rcases r with u | e <;> simp only [uncurry_apply_pair] at h
    · have hx1 := writer_end_section hs hx (by omega) c1
      have := ih x1 s (done ++ [cur]) List.nil (by rw [hx1.current]; simp; omega) hx1
        (by simp; omega) h
      rcases s with p | y
      · exact this
      · rwa [openAt_step (by omega)] at this
    · cases Result.ok_injective h
      exact ⟨e, rfl⟩

theorem openAt_length {done : List (List U8)} {cur : List U8} {id : Nat} (h : done.length + 1 ≤ id) :
    (openAt done cur id).1.length + 1 = id := by
  unfold openAt; split <;> simp <;> omega

theorem lenOf_append (done : List (List U8)) (cur bytes : List U8) (i : Nat) :
    lenOf done (cur ++ bytes) i =
      if i = done.length then (cur.length + bytes.length) % 2 ^ 64 else lenOf done cur i := by
  unfold lenOf
  by_cases h1 : i < done.length
  · simp [h1, Nat.ne_of_lt h1]
  · by_cases h2 : i = done.length
    · subst h2; simp
    · simp [h1, h2]

theorem writer_put {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x x' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8} {id : Usize}
    {bytes : Slice U8} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.put wi si x id bytes = Result.ok (.Ok (), x')) :
    done.length + 1 ≤ id.val ∧ id.val ≤ 20 ∧
      WriterAt abs x' (openAt done cur id.val).1 ((openAt done cur id.val).2 ++ bytes.val) := by
  have hc := hx.current
  unfold Kernel.flat.writer.Writer.put at h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact absurd h fail_ne_ok
  rename_i hge
  split at h
  swap
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact absurd h fail_ne_ok
  rename_i hle
  have hge' : done.length + 1 ≤ id.val := by have : x.current.val ≤ id.val := hge; omega
  have hle' : id.val ≤ 20 := by have : id.val ≤ (Kernel.flat.SECTIONS).val := hle; simpa [Kernel.flat.SECTIONS] using this
  refine ⟨hge', hle', ?_⟩
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hloop := writer_put_loop hs id hle' _ x sm done cur rfl hx hge' hsm
  rcases sm with p | y
  · obtain ⟨e, he⟩ := hloop
    have := Result.ok_injective h
    rw [this] at he
    exact nomatch he
  have hy := hloop
  generalize hO : openAt done cur id.val = O at hy
  obtain ⟨done', cur'⟩ := O
  have hlen' : done'.length + 1 = id.val := by have := openAt_length (cur := cur) hge'; rw [hO] at this; exact this
  dsimp only at hy ⊢
  obtain ⟨⟨r, t⟩, cw, h⟩ := bind_eq_ok h
  rcases r with u | e <;> simp only [uncurry_apply_pair] at h
  swap
  · have := Result.ok_injective h; simp only [Prod.mk.injEq] at this; exact nomatch this.1
  simp only [lift, Std.bind_ok] at h
  have hyc := hy.current
  have hi := wsub_one (show id.val = done'.length + 1 by omega)
  generalize Usize.wrapping_sub id 1#usize = iv at h hi
  obtain ⟨old, hold, h⟩ := bind_eq_ok h
  rw [arr_index _ _ (by omega)] at hold
  have hd : (default : U64) = 0#u64 := rfl
  have holdv : old.val = cur'.length % 2 ^ 64 := by
    rw [← Result.ok_injective hold, List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hi, hd,
      hy.lens _ (by omega), lenOf_cur]
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  have hx' := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at hx'
  subst hx'
  have ht := hs.write_all _ _ _ cw
  rw [hy.file, put_end (by rw [List.length_append, zeroHeader_length])] at ht
  have hclosed : done'.length ≠ 20 := by omega
  refine ⟨hyc, hy.le, fun h20 => absurd h20 hclosed, ?_, ?_, hy.integral⟩
  · change abs t = _
    rw [ht]
    simp [writerBody, List.append_assoc, Nat.add_assoc]
  · intro i hi17
    obtain ⟨a', ha', hav⟩ := spec_eq_ok (Array.update_spec y.lens iv
      (U64.wrapping_add old (UScalar.cast .U64 (Slice.len bytes)))
      (by have := y.lens.property; simp [Array.length]; omega))
    rw [ha] at ha'
    have hEq := Result.ok_injective ha'
    subst hEq
    change ((a.val.getD i 0#u64)).val = _
    rw [hav, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, lenOf_append]
    by_cases hii : i = done'.length
    · subst hii
      have h20 : y.lens.val.length = 20 := y.lens.property
      have hl : done'.length < y.lens.val.length := by omega
      simp only [hi, ↓reduceIte, hl, Option.getD_some]
      rw [u64_wadd, UScalar.wrapping_add_val_eq, holdv, UScalar.cast_val_eq, UScalar.size_def,
        Slice.len_val, show UScalarTy.U64.numBits = 64 from rfl, ← Nat.add_mod]
    · have hne : ¬ iv.val = i := by rw [hi]; exact Ne.symm hii
      simp only [hne, ↓reduceIte, hii]
      rw [← List.getD_eq_getElem?_getD]
      exact hy.lens i hi17


/-- The little-endian bytes of a word sequence, as `bytemuck::cast_slice` lays them out. -/
def leBytes32 (ws : List U32) : List U8 := ws.flatMap fun w => (core.num.U32.to_le_bytes w).val
def leBytes64 (ws : List U64) : List U8 := ws.flatMap fun w => (core.num.U64.to_le_bytes w).val

theorem cast32_val {words : Slice U32} {s : Slice U8}
    (h : bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U32.Insts.BytemuckPodPod)
      (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U8.Insts.BytemuckPodPod) words = Result.ok s) :
    s.val = leBytes32 words.val := by
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.u32ToBytes, KernelModel.FlatCast.encode,
    KernelModel.FlatCast.bounded] at h
  split at h
  · rename_i xs hxs
    split at hxs
    · cases hxs; cases Result.ok_injective h; rw [Slice.from_val]; rfl
    · cases hxs
  · exact absurd h fail_ne_ok

theorem cast64_val {words : Slice U64} {s : Slice U8}
    (h : bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U64.Insts.BytemuckPodPod)
      (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U8.Insts.BytemuckPodPod) words = Result.ok s) :
    s.val = leBytes64 words.val := by
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.u64ToBytes, KernelModel.FlatCast.encode,
    KernelModel.FlatCast.bounded] at h
  split at h
  · rename_i xs hxs
    split at hxs
    · cases hxs; cases Result.ok_injective h; rw [Slice.from_val]; rfl
    · cases hxs
  · exact absurd h fail_ne_ok

theorem writer_u32s {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x x' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8} {id : Usize}
    {words : Slice U32} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.u32s wi si x id words = Result.ok (.Ok (), x')) :
    done.length + 1 ≤ id.val ∧ id.val ≤ 20 ∧
      WriterAt abs x' (openAt done cur id.val).1 ((openAt done cur id.val).2 ++ leBytes32 words.val) := by
  unfold Kernel.flat.writer.Writer.u32s at h
  obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
  rw [← cast32_val hsb]
  exact writer_put hs hx h

theorem writer_u64s {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x x' : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8} {id : Usize}
    {words : Slice U64} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.u64s wi si x id words = Result.ok (.Ok (), x')) :
    done.length + 1 ≤ id.val ∧ id.val ≤ 20 ∧
      WriterAt abs x' (openAt done cur id.val).1 ((openAt done cur id.val).2 ++ leBytes64 words.val) := by
  unfold Kernel.flat.writer.Writer.u64s at h
  obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
  rw [← cast64_val hsb]
  exact writer_put hs hx h


/-! ### The header -/

/-- One step of the header's running end: the section's bytes, then padding to eight, as `u64`
arithmetic wraps. -/
def alignStep (e len : U64) : U64 :=
  UScalar.wrapping_add (UScalar.wrapping_add e len) 7#u64 &&& ~~~7#u64

theorem arr_next_cons {T : Type} {N : Usize} (x : T) (xs : List T) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N) ⟨x :: xs⟩ =
      Result.ok (some x, ⟨xs⟩) := rfl

theorem arr_next_nil {T : Type} {N : Usize} :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N) (⟨[]⟩ : core.array.iter.IntoIter T N) =
      Result.ok (none, ⟨[]⟩) := rfl

theorem extend_val {v v' : alloc.vec.Vec U8} {s : Slice U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Result.ok v') : v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    obtain ⟨s'', hs'', p⟩ := spec_eq_ok (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone)
      (fun _ _ => rfl))
    rw [hs'] at hs''
    cases Result.ok_injective hs''
    cases Result.ok_injective h
    simp [p.1]
  · exact absurd h fail_ne_ok

theorem finish_words_loop :
    ∀ (l : List U64) (hd r : alloc.vec.Vec U8),
      Kernel.flat.writer.Writer.finish_loop0_loop0 (⟨l⟩ : core.array.iter.IntoIter U64 6#usize) hd = Result.ok r →
      r.val = hd.val ++ leBytes64 l := by
  intro l
  induction l with
  | nil =>
    intro hd r h
    rw [Kernel.flat.writer.Writer.finish_loop0_loop0.eq_def, arr_next_nil] at h
    simp only [Std.bind_ok] at h
    cases Result.ok_injective h
    simp [leBytes64]
  | cons x xs ih =>
    intro hd r h
    rw [Kernel.flat.writer.Writer.finish_loop0_loop0.eq_def, arr_next_cons] at h
    simp only [Std.bind_ok, lift] at h
    obtain ⟨hd1, h1, h⟩ := bind_eq_ok h
    rw [ih _ _ h, extend_val h1, Array.val_to_slice]
    simp [leBytes64]


/-- A `u64` of a number, wrapped. -/
def u64of (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

theorem u64of_val (n : Nat) : (u64of n).val = n % 2 ^ 64 :=
  BitVec.toNat_ofNat _ _

theorem u64_ext {a b : U64} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [UScalar.val] at h; congr; exact BitVec.eq_of_toNat_eq h

/-- The directory entries the header gives sections `i, i + 1, …` of byte lengths `lens`, the
first starting at `off`: id, record width, record count and offset. -/
def dirWords : List U64 → Nat → U64 → List U64
  | [], _, _ => []
  | len :: l, i, off =>
    [u64of (i + 1), u64of (widths.getD i 0), u64of (len.val / widths.getD i 0), off] ++
      dirWords l (i + 1) (alignStep off len)

theorem finish_entry_words :
    ∀ (l : List U64) (hd r : alloc.vec.Vec U8),
      Kernel.flat.writer.Writer.finish_loop0_loop1_loop0 (⟨l⟩ : core.array.iter.IntoIter U64 4#usize) hd =
        Result.ok r →
      r.val = hd.val ++ leBytes64 l := by
  intro l
  induction l with
  | nil =>
    intro hd r h
    rw [Kernel.flat.writer.Writer.finish_loop0_loop1_loop0.eq_def, arr_next_nil] at h
    simp only [Std.bind_ok] at h
    cases Result.ok_injective h
    simp [leBytes64]
  | cons x xs ih =>
    intro hd r h
    rw [Kernel.flat.writer.Writer.finish_loop0_loop1_loop0.eq_def, arr_next_cons] at h
    simp only [Std.bind_ok, lift] at h
    obtain ⟨hd1, h1, h⟩ := bind_eq_ok h
    rw [ih _ _ h, extend_val h1, Array.val_to_slice]
    simp [leBytes64]

theorem add_val {ty : UScalarTy} {x y z : UScalar ty} (hmax : x.val + y.val ≤ UScalar.max ty)
    (h : x + y = Result.ok z) : z.val = x.val + y.val := by
  obtain ⟨z', h', p⟩ := spec_eq_ok (UScalar.add_spec hmax)
  rw [h] at h'
  cases Result.ok_injective h'
  exact p

theorem div_val {ty : UScalarTy} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x / y = Result.ok z) :
    z.val = x.val / y.val := by
  obtain ⟨z', h', p⟩ := UScalar.div_spec x hy
  rw [h] at h'
  cases Result.ok_injective h'
  exact p

theorem usize_max_big : 2 ^ 32 - 1 ≤ UScalar.max UScalarTy.Usize := by
  have := usize_big
  rw [UScalar.max_def]
  omega

theorem enum_next_nil (cnt : Usize) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U64 20#usize)
      ⟨(⟨[]⟩ : core.array.iter.IntoIter U64 20#usize), cnt⟩ = Result.ok (none, ⟨⟨[]⟩, cnt⟩) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  rw [show (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U64 20#usize).next ⟨[]⟩ =
    Result.ok (none, ⟨[]⟩) from rfl, Std.bind_ok]
  rfl

theorem enum_next_cons (x : U64) (xs : List U64) (cnt : Usize) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U64 20#usize)
      ⟨(⟨x :: xs⟩ : core.array.iter.IntoIter U64 20#usize), cnt⟩ =
      (do let c ← cnt + 1#usize; Result.ok (some (cnt, x), ⟨⟨xs⟩, c⟩)) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  rw [show (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U64 20#usize).next ⟨x :: xs⟩ =
    Result.ok (some x, ⟨xs⟩) from rfl, Std.bind_ok]
  rfl

theorem finish_entries_loop :
    ∀ (l : List U64) (cnt : Usize) (hd r : alloc.vec.Vec U8) (off : U64),
      cnt.val + l.length ≤ 20 →
      Kernel.flat.writer.Writer.finish_loop0_loop1
        ⟨(⟨l⟩ : core.array.iter.IntoIter U64 20#usize), cnt⟩ hd off = Result.ok r →
      r.val = hd.val ++ leBytes64 (dirWords l cnt.val off) := by
  intro l
  induction l with
  | nil =>
    intro cnt hd r off _ h
    rw [Kernel.flat.writer.Writer.finish_loop0_loop1.eq_def, enum_next_nil, Std.bind_ok] at h
    cases Result.ok_injective h
    simp [dirWords, leBytes64]
  | cons x xs ih =>
    intro cnt hd r off hlen h
    rw [Kernel.flat.writer.Writer.finish_loop0_loop1.eq_def, enum_next_cons] at h
    have hcnt : cnt.val < 20 := by simp at hlen; omega
    obtain ⟨⟨o, it1⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨c, hc, hn⟩ := bind_eq_ok hn
    have hcv := add_val (by have := usize_max_big; rw [show (1#usize : Usize).val = 1 from rfl]; omega) hc
    cases Result.ok_injective hn
    simp only [uncurry_apply_pair, lift, Std.bind_ok] at h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    simp only [hi3, Std.bind_ok] at h
    rw [arr_index _ _ hcnt] at hi3
    have hi3v : i3.val = widths.getD cnt.val 0 := by rw [← Result.ok_injective hi3]; exact widths_val _ hcnt
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi4v := div_val (by rw [hi3v]; exact Nat.pos_iff_ne_zero.mp (widths_pos _ hcnt)) hi4
    obtain ⟨it2, hit2, h⟩ := bind_eq_ok h
    obtain ⟨hd1, hhd1, h⟩ := bind_eq_ok h
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter] at hit2
    rw [← Result.ok_injective hit2, Array.make_val] at hhd1
    have e1 := finish_entry_words _ _ _ hhd1
    have e2 := ih c hd1 r _ (by rw [hcv]; simp at hlen; rw [show (1#usize : Usize).val = 1 from rfl]; omega) h
    rw [e2, e1, hcv, show (1#usize : Usize).val = 1 from rfl]
    have hw1 : UScalar.cast UScalarTy.U64 (Usize.wrapping_add cnt 1#usize) = u64of (cnt.val + 1) := by
      apply u64_ext
      rw [UScalar.cast_val_eq, wadd_one rfl (by omega), u64of_val]
      rfl
    have hw2 : i3 = u64of (widths.getD cnt.val 0) := by
      apply u64_ext; rw [hi3v, u64of_val]
      exact (Nat.mod_eq_of_lt (by have := widths_le cnt.val hcnt; omega)).symm
    have hw3 : i4 = u64of (x.val / widths.getD cnt.val 0) := by
      apply u64_ext; rw [hi4v, hi3v, u64of_val]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.hBounds)).symm
    have hal : U64.wrapping_add (U64.wrapping_add off x) 7#u64 &&& ~~~7#u64 = alignStep off x := by
      rw [alignStep, u64_wadd, u64_wadd]
    rw [hw1, hw2, hw3, hal]
    simp [dirWords, leBytes64]


/-- The section lengths a writer's counters hold. -/
def secLens (secs : List (List U8)) : List U64 := secs.map fun s => u64of s.length

/-- The header `finish` writes: magic, version and hash identifier, then the fingerprint, the
source, the declaration count, the section count and the end, then the directory. -/
def headerBytes (fp : U64) (source : U64 × U64) (count : U64) (lens : List U64) : List U8 :=
  Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++ Kernel.flat.HASH.val ++
    leBytes64 [fp, source.1, source.2, count, u64of 20, lens.foldl alignStep (u64of 728)] ++
    leBytes64 (dirWords lens 0 (u64of 728))

theorem lens_list {W : Type} {abs : W → FileSink} {x : Kernel.flat.writer.Writer W}
    {secs : List (List U8)} (hx : WriterAt abs x secs List.nil) (h20 : secs.length = 20) :
    x.lens.val = secLens secs := by
  have hl : x.lens.val.length = 20 := x.lens.property
  apply List.ext_getElem (by simp [secLens, hl, h20])
  intro i h1 h2
  apply u64_ext
  have := hx.lens i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  rw [this]
  simp [secLens, u64of_val, lenOf, show i < secs.length by omega]

theorem leBytes64_length (l : List U64) : (leBytes64 l).length = 8 * l.length := by
  induction l with
  | nil => simp [leBytes64]
  | cons x xs ih =>
    simp only [leBytes64, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, (core.num.U64.to_le_bytes x).property]
    simp; ring

theorem dirWords_length : ∀ (l : List U64) (i : Nat) (off : U64), (dirWords l i off).length = 4 * l.length
  | [], _, _ => rfl
  | _ :: l, i, off => by
    simp only [dirWords, List.length_append, List.length_cons, List.length_nil, dirWords_length l]
    ring

theorem headerBytes_length (fp : U64) (source : U64 × U64) (count : U64) (lens : List U64)
    (h : lens.length = 20) : (headerBytes fp source count lens).length = 728 := by
  simp only [headerBytes, List.length_append, leBytes64_length, dirWords_length, h,
    Kernel.flat.MAGIC.property, Kernel.flat.HASH.property, (core.num.U64.to_le_bytes _).property]
  rfl

theorem put_at_zero {a b s : List U8} (hs : s.length = a.length) (hne : s ≠ []) :
    (⟨a ++ b, 0⟩ : FileSink).put s = ⟨s ++ b, s.length⟩ := by
  unfold FileSink.put
  rw [ite_eq_right hne]
  simp [hs]

/-! ### Reading the stream back -/

theorem leValue_toLEBytes : ∀ (w : Nat) (b : BitVec w), w % 8 = 0 → leValue b.toLEBytes = b.toNat := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro b hw
    unfold BitVec.toLEBytes
    split
    · rename_i hpos
      simp only [leValue]
      rw [ih (w - 8) (by omega) _ (by omega)]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hb := b.isLt
      have hlt : b.toNat / 2 ^ 8 < 2 ^ (w - 8) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        exact hb
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · have : w = 0 := by omega
      subst this
      simp only [leValue]
      have := b.isLt
      simp at this
      omega

theorem le_bytes_value (w : U64) : leValue ((core.num.U64.to_le_bytes w).val.map U8.bv) = w.val := by
  have h : (core.num.U64.to_le_bytes w).val.map U8.bv = w.bv.toLEBytes := by
    simp [core.num.U64.to_le_bytes, Array.from_val, List.map_map]
  rw [h, leValue_toLEBytes _ _ (by rfl)]
  rfl


/-- The byte view of a list of bytes no longer than a slice can be. -/
def bytesOfL (l : List U8) : ByteArray := ⟨(l.map fun x => UInt8.ofNat x.val).toArray⟩

theorem bytesOfL_size (l : List U8) : (bytesOfL l).size = l.length := by
  simp [bytesOfL, ByteArray.size]

theorem bytesOfL_eq (l : List U8) (h : l.length ≤ Usize.max) : bytesOfL l = bytesOf (Slice.from l h) := by
  simp [bytesOfL, bytesOf, Slice.from_val]

/-- A little-endian word read where `to_le_bytes` wrote it. -/
theorem word_at (pre post : List U8) (w : U64) (hmax : (pre ++ (core.num.U64.to_le_bytes w).val ++ post).length ≤ Usize.max) :
    leNat (bytesOfL (pre ++ (core.num.U64.to_le_bytes w).val ++ post)) pre.length 8 = some w.val := by
  have hX : (core.num.U64.to_le_bytes w).val.length = 8 := (core.num.U64.to_le_bytes w).property
  rw [bytesOfL_eq _ hmax, leNat_bytesOf, dite_eq_left (by simp only [Slice.from_val, List.length_append, hX]; omega)]
  refine congrArg some ?_
  rw [← le_bytes_value w, leValue_eight _ hX]
  simp only [Slice.from_val, List.append_assoc]
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem_append_right (Nat.le_refl _), Nat.sub_self]
  simp only [List.getElem_append_left (by omega : 0 < (core.num.U64.to_le_bytes w).val.length),
    List.getElem_append_left (by omega : 1 < (core.num.U64.to_le_bytes w).val.length),
    List.getElem_append_left (by omega : 2 < (core.num.U64.to_le_bytes w).val.length),
    List.getElem_append_left (by omega : 3 < (core.num.U64.to_le_bytes w).val.length),
    List.getElem_append_left (by omega : 4 < (core.num.U64.to_le_bytes w).val.length),
    List.getElem_append_left (by omega : 5 < (core.num.U64.to_le_bytes w).val.length),
    List.getElem_append_left (by omega : 6 < (core.num.U64.to_le_bytes w).val.length),
    List.getElem_append_left (by omega : 7 < (core.num.U64.to_le_bytes w).val.length)]


theorem leBytes64_split (ws : List U64) (j : Nat) (hj : j < ws.length) :
    leBytes64 ws = leBytes64 (ws.take j) ++ (core.num.U64.to_le_bytes ws[j]).val ++ leBytes64 (ws.drop (j + 1)) := by
  have e : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j ws, List.drop_eq_getElem_cons hj]
  conv_lhs => rw [e]
  simp only [leBytes64, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- The `j`-th word of a little-endian word sequence, read back. -/
theorem word_in (A B : List U8) (ws : List U64) (j : Nat) (hj : j < ws.length)
    (hmax : (A ++ leBytes64 ws ++ B).length ≤ Usize.max) :
    leNat (bytesOfL (A ++ leBytes64 ws ++ B)) (A.length + 8 * j) 8 = some ws[j].val := by
  have e : A ++ leBytes64 ws ++ B =
      (A ++ leBytes64 (ws.take j)) ++ (core.num.U64.to_le_bytes ws[j]).val ++ (leBytes64 (ws.drop (j + 1)) ++ B) := by
    rw [leBytes64_split ws j hj]; simp [List.append_assoc]
  have hl : (A ++ leBytes64 (ws.take j)).length = A.length + 8 * j := by
    rw [List.length_append, leBytes64_length, List.length_take, Nat.min_eq_left (by omega)]
  rw [e, ← hl]
  rw [e] at hmax
  exact word_at _ _ _ hmax

/-- The running offset of section `i`. -/
def offAt (lens : List U64) (o : U64) (i : Nat) : U64 := (lens.take i).foldl alignStep o

theorem dirWords_get : ∀ (lens : List U64) (i0 : Nat) (o : U64) (i : Nat), i < lens.length →
    (dirWords lens i0 o)[4 * i]? = some (u64of (i0 + i + 1)) ∧
    (dirWords lens i0 o)[4 * i + 1]? = some (u64of (widths.getD (i0 + i) 0)) ∧
    (dirWords lens i0 o)[4 * i + 2]? = some (u64of (lens[i]!.val / widths.getD (i0 + i) 0)) ∧
    (dirWords lens i0 o)[4 * i + 3]? = some (offAt lens o i)
  | [], _, _, _, h => by simp at h
  | len :: l, i0, o, i, h => by
    cases i with
    | zero => simp [dirWords, offAt]
    | succ i =>
      obtain ⟨h1, h2, h3, h4⟩ := dirWords_get l (i0 + 1) (alignStep o len) i (by simp at h; omega)
      have sh : ∀ k, (dirWords (len :: l) i0 o)[4 * (i + 1) + k]? =
          (dirWords l (i0 + 1) (alignStep o len))[4 * i + k]? := by
        intro k
        simp only [dirWords, List.cons_append]
        rw [show 4 * (i + 1) + k = (4 * i + k) + 1 + 1 + 1 + 1 by ring]
        simp only [List.getElem?_cons_succ, List.nil_append]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := sh 0; simp only [Nat.add_zero] at this; rw [this, h1, show i0 + 1 + i + 1 = i0 + (i + 1) + 1 by omega]
      · rw [sh 1, h2, show i0 + 1 + i = i0 + (i + 1) by omega]
      · rw [sh 2, h3, show i0 + 1 + i = i0 + (i + 1) by omega]; simp
      · rw [sh 3, h4]; simp [offAt]


/-- Where section `i` starts in a finished stream. -/
def natOff (secs : List (List U8)) (i : Nat) : Nat := 728 + ((secs.take i).map padTo8).flatten.length

theorem padTo8_length (s : List U8) : (padTo8 s).length = alignUp8 s.length := by
  simp only [padTo8, List.length_append, List.length_replicate, alignUp8, alignDown8]
  omega

theorem natOff_zero (secs : List (List U8)) : natOff secs 0 = 728 := by simp [natOff]

theorem natOff_succ (secs : List (List U8)) (i : Nat) (h : i < secs.length) :
    natOff secs (i + 1) = natOff secs i + alignUp8 secs[i].length := by
  simp only [natOff, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append,
    List.flatten_append, List.length_append, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, padTo8_length]
  omega

theorem natOff_mono (secs : List (List U8)) {i j : Nat} (h : i ≤ j) : natOff secs i ≤ natOff secs j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij; exact Nat.le_refl _
    · have := ih (by omega)
      by_cases hj : j < secs.length
      · rw [natOff_succ secs j hj]; omega
      · simp only [natOff] at this ⊢
        rw [List.take_of_length_le (by omega : secs.length ≤ j + 1)]
        rw [List.take_of_length_le (by omega : secs.length ≤ j)] at this
        exact this

theorem natOff_mod8 (secs : List (List U8)) (i : Nat) : natOff secs i % 8 = 0 := by
  induction i with
  | zero => rw [natOff_zero]
  | succ i ih =>
    by_cases h : i < secs.length
    · rw [natOff_succ secs i h]; simp only [alignUp8, alignDown8]; omega
    · simp only [natOff] at ih ⊢
      rw [List.take_of_length_le (by omega : secs.length ≤ i + 1)]
      rw [List.take_of_length_le (by omega : secs.length ≤ i)] at ih
      exact ih

theorem natOff_all (secs : List (List U8)) (h : secs.length = 20) :
    natOff secs 20 = 728 + (writerBody secs List.nil).length := by
  simp [natOff, writerBody, List.take_of_length_le (by omega : secs.length ≤ 20)]

theorem alignStep_val {o len : U64} (h : o.val + len.val + 7 < 2 ^ 64) :
    (alignStep o len).val = alignUp8 (o.val + len.val) := by
  rw [alignStep, and_not7_val, UScalar.wrapping_add_val_eq, UScalar.wrapping_add_val_eq,
    show (7#u64 : U64).val = 7 from rfl, UScalar.size_def, show UScalarTy.U64.numBits = 64 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rfl

theorem offAt_val (secs : List (List U8)) (h20 : secs.length = 20) (hb : natOff secs 20 < 2 ^ 64) :
    ∀ i, i ≤ 20 → (offAt (secLens secs) (u64of 728) i).val = natOff secs i := by
  intro i
  induction i with
  | zero => intro _; simp [offAt, u64of_val, natOff_zero]
  | succ i ih =>
    intro hi
    have hlt : i < secs.length := by omega
    have hi' := ih (by omega)
    have hle := natOff_mono secs (show i + 1 ≤ 20 by omega)
    rw [natOff_succ secs i hlt] at hle ⊢
    have hlen : (u64of secs[i].length).val = secs[i].length := by
      rw [u64of_val, Nat.mod_eq_of_lt]; simp only [alignUp8, alignDown8] at hle; omega
    have e : offAt (secLens secs) (u64of 728) (i + 1) = alignStep (offAt (secLens secs) (u64of 728) i) (u64of secs[i].length) := by
      simp only [offAt, secLens]
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hlt]
      simp [List.foldl_append]
    have h8 := natOff_mod8 secs 20
    have hbd : (offAt (secLens secs) (u64of 728) i).val + (u64of secs[i].length).val + 7 < 2 ^ 64 := by
      rw [hi', hlen]; simp only [alignUp8, alignDown8] at hle; omega
    rw [e, alignStep_val hbd, hi', hlen]
    have := natOff_mod8 secs i
    simp only [alignUp8, alignDown8]
    omega


theorem writer_finish_header {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {x : Kernel.flat.writer.Writer W} {secs : List (List U8)} (hx : WriterAt abs x secs List.nil)
    (h20 : secs.length = 20) {count : Usize} {source : U64 × U64} {w : W}
    {fp : U64} (hfp : _root_.flat.fingerprint = Result.ok fp)
    (h : Kernel.flat.writer.Writer.finish_loop0 wi si x count source = Result.ok (.Ok w)) :
    abs w = ⟨headerBytes fp source (u64of count.val) (secLens secs) ++
      writerBody secs List.nil, ((secLens secs).foldl alignStep (u64of 728)).val⟩ ∧
      natOff secs 20 ≤ Isize.max.toNat := by
  rw [Kernel.flat.writer.Writer.finish_loop0.eq_def] at h
  have hc := hx.current
  have hnot : ¬ x.current ≤ Kernel.flat.SECTIONS := by
    intro hle; have : x.current.val ≤ (Kernel.flat.SECTIONS).val := hle
    simp [Kernel.flat.SECTIONS] at this; omega
  simp only [hnot, ↓reduceIte] at h
  -- the measured end
  obtain ⟨⟨r0, t0⟩, c0, h⟩ := bind_eq_ok h
  rcases r0 with val | e0 <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h ok_err_ne_ok_ok
  obtain ⟨hpv, ht0⟩ := hs.stream_position _ _ _ c0
  rw [hx.file] at hpv
  simp only at hpv
  have hval : val.val = natOff secs 20 := by rw [hpv, natOff_all secs h20]
  simp only [lift, Std.bind_ok] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact absurd h ok_err_ne_ok_ok
  rename_i hle
  have hmax : natOff secs 20 ≤ Isize.max.toNat := by
    rw [← hval]
    have hle' : ¬ val.val > (IScalar.hcast UScalarTy.U64 core.num.Isize.MAX).val := by
      simpa [UScalar.lt_equiv] using hle
    have hcast : (IScalar.hcast UScalarTy.U64 core.num.Isize.MAX).val = Isize.max.toNat := by
      rw [IScalar.hcast_val_eq]
      rcases System.Platform.numBits_eq with hn | hn <;>
        simp [core.num.Isize.MAX, Isize.max, Isize.numBits, hn, UScalarTy.U64_numBits_eq]
    omega
  have hb : natOff secs 20 < 2 ^ 64 := by rw [← hval]; exact val.hBounds
  have hev : val = (secLens secs).foldl alignStep (u64of 728) := by
    apply u64_ext
    have := offAt_val secs h20 hb 20 (Nat.le_refl _)
    simp only [offAt, List.take_of_length_le (show (secLens secs).length ≤ 20 by simp [secLens, h20])] at this
    rw [this, hval]
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hiv : i = u64of 728 := by
    obtain ⟨i', hi', p⟩ := spec_eq_ok header_spec
    rw [hi] at hi'; cases Result.ok_injective hi'
    apply u64_ext; rw [p, u64of_val]; rfl
  subst hiv
  simp only [hi, Std.bind_ok, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter] at h
  have hlens := lens_list hx h20
  obtain ⟨h1, hh1, h⟩ := bind_eq_ok h
  obtain ⟨h2, hh2, h⟩ := bind_eq_ok h
  obtain ⟨h3, hh3, h⟩ := bind_eq_ok h
  obtain ⟨fpb, hfpb, h⟩ := bind_eq_ok h
  have hfpv : fpb = fp := by
    have := hfpb.symm.trans hfp
    exact Result.ok_injective this
  subst hfpv
  obtain ⟨h4, hh4, h⟩ := bind_eq_ok h
  obtain ⟨it2, hit2, h⟩ := bind_eq_ok h
  have hit2v : it2 = ⟨⟨x.lens.val⟩, 0#usize⟩ := (Result.ok_injective hit2).symm
  subst hit2v
  obtain ⟨h5, hh5, h⟩ := bind_eq_ok h
  have e1 := extend_val hh1
  have e2 := extend_val hh2
  have e3 := extend_val hh3
  have e4 := finish_words_loop _ _ _ hh4
  rw [Array.make_val] at e4
  have e5 := finish_entries_loop _ _ _ _ _ (by rw [hlens]; simp [secLens, h20]) hh5
  have hcnt : UScalar.cast UScalarTy.U64 count = u64of count.val := by
    apply u64_ext; rw [UScalar.cast_val_eq, u64of_val]; rfl
  have hsec : UScalar.cast UScalarTy.U64 Kernel.flat.SECTIONS = u64of 20 := by
    apply u64_ext; rw [UScalar.cast_val_eq, u64of_val]; simp [Kernel.flat.SECTIONS]
  have hH : h5.val = headerBytes fpb source (u64of count.val) (secLens secs) := by
    rw [e5, e4, e3, e2, e1, hev, hcnt, hsec, hlens]
    simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, headerBytes,
      List.append_assoc]
    rfl
  have hHl := headerBytes_length fpb source (u64of count.val) (secLens secs)
    (by simp [secLens, h20])
  obtain ⟨⟨r, t⟩, c1, h⟩ := bind_eq_ok h
  rcases r with n0 | e0 <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h ok_err_ne_ok_ok
  obtain ⟨⟨r, t1⟩, c2, h⟩ := bind_eq_ok h
  rcases r with u1 | e1 <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h ok_err_ne_ok_ok
  obtain ⟨⟨r, t2⟩, c3, h⟩ := bind_eq_ok h
  rcases r with n2 | e2 <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h ok_err_ne_ok_ok
  obtain ⟨⟨r, t3⟩, c4, h⟩ := bind_eq_ok h
  rcases r with u3 | e3 <;> simp only [uncurry_apply_pair] at h
  swap; · exact absurd h ok_err_ne_ok_ok
  have hw := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at hw
  subst hw
  obtain ⟨p1, s1⟩ := hs.seek _ _ _ _ c1
  have s2 := hs.write_all _ _ _ c2
  obtain ⟨p3, s3⟩ := hs.seek _ _ _ _ c3
  have s4 := hs.flush _ _ c4
  simp only [FileSink.seekPos, Option.some.injEq] at p1 p3
  refine ⟨?_, hmax⟩
  rw [s4, s3, s2, s1, ht0, hx.file]
  have hdv : (alloc.vec.Vec.deref h5).val = h5.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  rw [hdv, hH]
  have hne : headerBytes fpb source (u64of count.val) (secLens secs) ≠ [] := by
    intro hn; rw [hn] at hHl; simp at hHl
  rw [← p1, show ((0#u64 : U64)).val = 0 from rfl,
    put_at_zero (by rw [hHl, zeroHeader_length]) hne, ← p3, hev]


/-- The sections a finished writer holds: the ended ones, the open one, and empty ones up to
twenty. -/
def closedSecs (done : List (List U8)) (cur : List U8) : List (List U8) := (openAt done cur 21).1

theorem writer_finish {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {count : Usize} {source : U64 × U64} {fp : U64} (hfp : _root_.flat.fingerprint = Result.ok fp) :
    ∀ (k : Nat) (x : Kernel.flat.writer.Writer W) (done : List (List U8)) (cur : List U8) (w : W),
      21 - x.current.val = k → WriterAt abs x done cur →
      Kernel.flat.writer.Writer.finish_loop0 wi si x count source = Result.ok (.Ok w) →
      abs w = ⟨headerBytes fp source (u64of count.val) (secLens (closedSecs done cur)) ++
        writerBody (closedSecs done cur) List.nil,
        ((secLens (closedSecs done cur)).foldl alignStep (u64of 728)).val⟩ ∧
      (closedSecs done cur).length = 20 ∧
      (∀ i (h : i < (closedSecs done cur).length),
        ((closedSecs done cur)[i].length % 2 ^ 64) % widths.getD i 0 = 0) ∧
      natOff (closedSecs done cur) 20 ≤ Isize.max.toNat := by
  intro k
  induction k with
  | zero =>
    intro x done cur w hk hx h
    have hc := hx.current
    have h20 : done.length = 20 := by have := hx.le; omega
    have hcur := hx.closed h20
    subst hcur
    unfold closedSecs
    rw [openAt_le (by omega)]
    obtain ⟨hw, hm⟩ := writer_finish_header hs hx h20 hfp h
    exact ⟨hw, h20, hx.integral, hm⟩
  | succ k ih =>
    intro x done cur w hk hx h
    have hc := hx.current
    have hlt : done.length < 20 := by omega
    rw [Kernel.flat.writer.Writer.finish_loop0.eq_def] at h
    have hle : x.current ≤ Kernel.flat.SECTIONS := by
      change x.current.val ≤ (Kernel.flat.SECTIONS).val
      simp [Kernel.flat.SECTIONS]; omega
    simp only [hle, ↓reduceIte] at h
    obtain ⟨⟨r, x1⟩, c1, h⟩ := bind_eq_ok h
    rcases r with u | e <;> simp only [uncurry_apply_pair] at h
    swap; · exact absurd h ok_err_ne_ok_ok
    have hx1 := writer_end_section hs hx hlt c1
    have := ih x1 (done ++ [cur]) List.nil w (by rw [hx1.current]; simp; omega) hx1 h
    unfold closedSecs at this ⊢
    rwa [openAt_step (by omega)] at this

/-- What a finished writer leaves on its sink: the header and the padded sections, twenty of
them, each of whole records. -/
theorem writer_finish_ok {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {count : Usize} {source : U64 × U64} {x : Kernel.flat.writer.Writer W} {done : List (List U8)}
    {cur : List U8} {w : W} (hx : WriterAt abs x done cur)
    {fp : U64} (hfp : _root_.flat.fingerprint = Result.ok fp)
    (h : Kernel.flat.writer.Writer.finish wi si x count source = Result.ok (.Ok w)) :
    abs w = ⟨headerBytes fp source (u64of count.val) (secLens (closedSecs done cur)) ++
        writerBody (closedSecs done cur) List.nil,
        ((secLens (closedSecs done cur)).foldl alignStep (u64of 728)).val⟩ ∧
      (closedSecs done cur).length = 20 ∧
      (∀ i (h : i < (closedSecs done cur).length),
        ((closedSecs done cur)[i].length % 2 ^ 64) % widths.getD i 0 = 0) ∧
      natOff (closedSecs done cur) 20 ≤ Isize.max.toNat :=
  writer_finish hs hfp _ x done cur w rfl hx h

/-- The stream a finished writer leaves: the header, then the padded sections. -/
def streamOf (fp : U64) (source : U64 × U64) (count : U64) (secs : List (List U8)) : List U8 :=
  headerBytes fp source count (secLens secs) ++ writerBody secs List.nil

/-- The header before its directory. -/
def headerFront (fp : U64) (source : U64 × U64) (count : U64) (lens : List U64) : List U8 :=
  Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++ Kernel.flat.HASH.val ++
    leBytes64 [fp, source.1, source.2, count, u64of 20, lens.foldl alignStep (u64of 728)]

theorem headerFront_length (fp : U64) (source : U64 × U64) (count : U64) (lens : List U64) :
    (headerFront fp source count lens).length = 88 := by
  simp only [headerFront, List.length_append, leBytes64_length, Kernel.flat.MAGIC.property,
    Kernel.flat.HASH.property, (core.num.U64.to_le_bytes _).property]
  rfl

theorem streamOf_eq (fp : U64) (source : U64 × U64) (count : U64) (secs : List (List U8)) :
    streamOf fp source count secs = headerFront fp source count (secLens secs) ++
      leBytes64 (dirWords (secLens secs) 0 (u64of 728)) ++ writerBody secs List.nil := by
  simp [streamOf, headerBytes, headerFront, List.append_assoc]

theorem streamOf_length (fp : U64) (source : U64 × U64) (count : U64) (secs : List (List U8))
    (h20 : secs.length = 20) : (streamOf fp source count secs).length = natOff secs 20 := by
  rw [natOff_all secs h20, streamOf, List.length_append, headerBytes_length _ _ _ _ (by simp [secLens, h20])]

/-- The directory word `k` of entry `i`, read back. -/
theorem entry_word (fp : U64) (source : U64 × U64) (count : U64) (secs : List (List U8))
    (h20 : secs.length = 20) (hmax : (streamOf fp source count secs).length ≤ Usize.max)
    (i k : Nat) (hi : i < 20) (hk : k < 4) (w : U64)
    (hw : (dirWords (secLens secs) 0 (u64of 728))[4 * i + k]? = some w) :
    leNat (bytesOfL (streamOf fp source count secs)) (88 + 32 * i + 8 * k) 8 = some w.val := by
  have hj : 4 * i + k < (dirWords (secLens secs) 0 (u64of 728)).length := by
    rw [dirWords_length]; simp [secLens, h20]; omega
  have := word_in (headerFront fp source count (secLens secs)) (writerBody secs List.nil)
    (dirWords (secLens secs) 0 (u64of 728)) (4 * i + k) hj (by rw [← streamOf_eq]; exact hmax)
  rw [← streamOf_eq, headerFront_length] at this
  rw [show 88 + 32 * i + 8 * k = 88 + 8 * (4 * i + k) by ring, this]
  rw [List.getElem?_eq_getElem hj] at hw
  cases hw; rfl


theorem usize_max_lt : Usize.max < 2 ^ 64 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]

theorem readEntry_stream (f : ImageFormat) (fp : U64) (source : U64 × U64) (count : U64)
    (secs : List (List U8)) (h20 : secs.length = 20)
    (hint : ∀ i (h : i < 20), secs[i].length % widths.getD i 0 = 0)
    (hsz : (streamOf fp source count secs).length ≤ f.isizeMax) (hiu : f.isizeMax ≤ Usize.max)
    (huu : f.isizeMax ≤ f.usizeMax) (i : Nat) (hi : i < 20) :
    readEntry f (bytesOfL (streamOf fp source count secs)) i (natOff secs i) (88 + 32 * i) =
      .ok ((secs[i].length / widths.getD i 0, natOff secs i, natOff secs (i + 1)), 88 + 32 * (i + 1)) := by
  have hmax : (streamOf fp source count secs).length ≤ Usize.max := Nat.le_trans hsz hiu
  have hlen := streamOf_length fp source count secs h20
  have hb : natOff secs 20 < 2 ^ 64 := by have := usize_max_lt; omega
  have hsi : i < secs.length := by omega
  obtain ⟨h1, h2, h3, h4⟩ := dirWords_get (secLens secs) 0 (u64of 728) i (by simp [secLens, h20]; omega)
  have w1 := entry_word fp source count secs h20 hmax i 0 hi (by decide) _ h1
  have w2 := entry_word fp source count secs h20 hmax i 1 hi (by decide) _ h2
  have w3 := entry_word fp source count secs h20 hmax i 2 hi (by decide) _ h3
  have w4 := entry_word fp source count secs h20 hmax i 3 hi (by decide) _ h4
  have hW := widths_pos i hi
  have hWl := widths_le i hi
  have hle := natOff_mono secs (show i + 1 ≤ 20 by omega)
  rw [natOff_succ secs i hsi] at hle
  have hsec : secs[i].length ≤ natOff secs 20 := by simp only [alignUp8, alignDown8] at hle; omega
  have v1 : (u64of (0 + i + 1)).val = i + 1 := by
    rw [u64of_val, Nat.zero_add]; exact Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)
  have v2 : (u64of (widths.getD (0 + i) 0)).val = widths.getD i 0 := by
    rw [u64of_val, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have hli : ((secLens secs)[i]!).val = secs[i].length := by
    simp only [secLens, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hsi,
      Option.map_some, Option.getD_some, u64of_val]
    exact Nat.mod_eq_of_lt (by omega)
  have v3 : (u64of ((secLens secs)[i]!.val / widths.getD (0 + i) 0)).val = secs[i].length / widths.getD i 0 := by
    rw [u64of_val, hli, Nat.zero_add]; exact Nat.mod_eq_of_lt (by have := Nat.div_le_self secs[i].length (widths.getD i 0); omega)
  have v4 := offAt_val secs h20 hb i (by omega)
  rw [v1] at w1; rw [v2] at w2; rw [v3] at w3; rw [v4] at w4
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at w1 w2 w3 w4
  have hdiv : secs[i].length / widths.getD i 0 * widths.getD i 0 = secs[i].length :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hint i hi))
  rw [show 88 + 32 * i + 8 * 1 = 88 + 32 * i + 8 by ring] at w2
  rw [show 88 + 32 * i + 8 * 2 = 88 + 32 * i + 8 + 8 by ring] at w3
  rw [show 88 + 32 * i + 8 * 3 = 88 + 32 * i + 8 + 8 + 8 by ring] at w4
  have h8 := natOff_mod8 secs i
  have h8' := natOff_mod8 secs 20
  have hnext : alignDown8 (natOff secs i + secs[i].length + 7) = natOff secs i + alignUp8 secs[i].length := by
    simp only [alignUp8, alignDown8]; omega
  simp only [readEntry, readWord, w1, w2, w3, w4, except_ok_bind, hdiv,
    checkedU64_lt (show secs[i].length < 2 ^ 64 by omega),
    checkedU64_lt (show natOff secs i + secs[i].length < 2 ^ 64 by simp only [alignUp8, alignDown8] at hle; omega),
    checkedU64_lt (show natOff secs i + secs[i].length + 7 < 2 ^ 64 by simp only [alignUp8, alignDown8] at hle; omega),
    hnext, ne_eq, not_true_eq_false, false_or, or_false, h8, bytesOfL_size, hlen]
  have hdl := Nat.div_le_self secs[i].length (widths.getD i 0)
  split_ifs <;> (try (exfalso; omega))
  rw [natOff_succ secs i hsi, show 88 + 32 * i + 8 + 8 + 8 + 8 = 88 + 32 * (i + 1) by ring]


theorem readEntries_stream (f : ImageFormat) (fp : U64) (source : U64 × U64) (count : U64)
    (secs : List (List U8)) (h20 : secs.length = 20)
    (hint : ∀ i (h : i < 20), secs[i].length % widths.getD i 0 = 0)
    (hsz : (streamOf fp source count secs).length ≤ f.isizeMax) (hiu : f.isizeMax ≤ Usize.max)
    (huu : f.isizeMax ≤ f.usizeMax) :
    ∀ m k, k + m = 20 →
      readEntries f (bytesOfL (streamOf fp source count secs)) m k (natOff secs k) (88 + 32 * k) =
        .ok ((List.range m).map (fun j => (secs.getD (k + j) List.nil).length / widths.getD (k + j) 0),
          (List.range m).map (fun j => natOff secs (k + j)), natOff secs 20) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have : k = 20 := by omega
    subst this
    simp [readEntries]
  | succ m ih =>
    intro k hk
    simp only [readEntries]
    rw [readEntry_stream f fp source count secs h20 hint hsz hiu huu k (by omega), except_ok_bind]
    dsimp only
    rw [ih (k + 1) (by omega), except_ok_bind]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    have hk' : k < secs.length := by omega
    have hg : secs.getD k List.nil = secs[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    rw [hg]
    have e1 : (fun j => (secs.getD (k + 1 + j) List.nil).length / widths.getD (k + 1 + j) 0) =
        ((fun j => (secs.getD (k + j) List.nil).length / widths.getD (k + j) 0) ∘ Nat.succ) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j]
    have e2 : (fun j => natOff secs (k + 1 + j)) = ((fun j => natOff secs (k + j)) ∘ Nat.succ) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j]
    rw [e1, e2]


theorem bytes_in (pre X post : List U8) (hmax : (pre ++ X ++ post).length ≤ Usize.max) :
    bytesAt (bytesOfL (pre ++ X ++ post)) pre.length X.length = some (u8s X) := by
  rw [bytesOfL_eq _ hmax, bytesAt_bytesOf, Slice.from_val, ite_eq_left (by simp)]
  simp [List.slice, u8s, List.append_assoc]

/-- The directory of a finished stream: its declaration count, each section's record count and
offset. -/
def streamDir (count : Nat) (secs : List (List U8)) : Directory :=
  ⟨count, (List.range 20).map (fun j => (secs.getD j List.nil).length / widths.getD j 0),
    (List.range 20).map (natOff secs)⟩

/-- The checks `Image::load` makes after the directory: the count relations, the hint directory
and the table capacities. -/
def DirChecks (d : Directory) (b : ByteArray) : Prop :=
  countsOK d.countOf (2 ^ 32 - 1) = true ∧
    d.countOf HINT_TABLE = hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 ∧
    leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 = some (d.countOf HINTS) ∧
    capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) = true ∧
    capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) = true ∧
    capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) = true

theorem loadDirectory_stream (fp : U64) (source : U64 × U64) (count : Usize) (secs : List (List U8))
    (h20 : secs.length = 20) (hint : ∀ i (h : i < 20), secs[i].length % widths.getD i 0 = 0)
    (hsz : (streamOf fp source (u64of count.val) secs).length ≤ Isize.max.toNat)
    (hchk : DirChecks (streamDir count.val secs)
      (bytesOfL (streamOf fp source (u64of count.val) secs))) :
    loadDirectory (formatOf source fp)
      (bytesOfL (streamOf fp source (u64of count.val) secs)) =
      .ok (streamDir count.val secs) := by
  set c64 := u64of count.val
  set S := streamOf fp source c64 secs with hSdef
  set six : List U64 := [fp, source.1, source.2, c64, u64of 20, (secLens secs).foldl alignStep (u64of 728)]
  set dir := dirWords (secLens secs) 0 (u64of 728)
  set body := writerBody secs List.nil
  have hiu : Isize.max.toNat ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
  have hmax : S.length ≤ Usize.max := Nat.le_trans hsz hiu
  have hlen := streamOf_length fp source c64 secs h20
  have hb : natOff secs 20 < 2 ^ 64 := by rw [← hlen]; exact Nat.lt_of_le_of_lt hmax usize_max_lt
  have hS : S = Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
      Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body) := by
    simp [hSdef, streamOf, headerBytes, List.append_assoc, six, dir, body]
  have hM : (Kernel.flat.MAGIC.val).length = 8 := Kernel.flat.MAGIC.property
  have hV : (core.num.U64.to_le_bytes Kernel.flat.VERSION).val.length = 8 := (core.num.U64.to_le_bytes _).property
  have hH : (Kernel.flat.HASH.val).length = 24 := Kernel.flat.HASH.property
  have r1 : bytesAt (bytesOfL S) 0 8 = some magic := by
    have := bytes_in List.nil Kernel.flat.MAGIC.val ((core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
      Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body))
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.nil_append, List.length_nil, hM, List.append_assoc] at this
    rw [hS]; simpa [List.append_assoc, magic_eq] using this
  have r2 : leNat (bytesOfL S) 8 8 = some version := by
    have := word_at Kernel.flat.MAGIC.val (Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body)) Kernel.flat.VERSION
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    rw [hM, version_val] at this
    rw [hS]; simpa [List.append_assoc] using this
  have r3 : bytesAt (bytesOfL S) 16 24 = some hashId := by
    have := bytes_in (Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val) Kernel.flat.HASH.val
      (leBytes64 six ++ (leBytes64 dir ++ body)) (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.length_append, hM, hV, hH] at this
    rw [hS]; simpa [List.append_assoc, hash_eq] using this
  have rw6 : ∀ j (hj : j < 6), leNat (bytesOfL S) (40 + 8 * j) 8 = some (six[j]'(by simp [six]; omega)).val := by
    intro j hj
    have := word_in (Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
      Kernel.flat.HASH.val) (leBytes64 dir ++ body) six j (by simp [six]; omega)
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.length_append, hM, hV, hH] at this
    rw [hS]; simpa [List.append_assoc] using this
  have e0 := rw6 0 (by decide)
  have e1 := rw6 1 (by decide)
  have e2 := rw6 2 (by decide)
  have e3 := rw6 3 (by decide)
  have e4 := rw6 4 (by decide)
  have e5 := rw6 5 (by decide)
  have hentries := readEntries_stream (formatOf source fp) fp source c64 secs h20 hint hsz hiu
    (show Isize.max.toNat ≤ Usize.max from hiu) 20 0 rfl
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, natOff_zero] at hentries
  have v5 : ((secLens secs).foldl alignStep (u64of 728)).val = natOff secs 20 := by
    have := offAt_val secs h20 hb 20 (Nat.le_refl _)
    simp only [offAt, List.take_of_length_le (show (secLens secs).length ≤ 20 by simp [secLens, h20])] at this
    exact this
  have vc : c64.val = count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le count.hBounds (Nat.pow_le_pow_right (by decide)
      (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
  have v20 : (u64of 20).val = 20 := by rw [u64of_val]; rfl
  simp only [six, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3 e4 e5
  rw [v5] at e5; rw [vc] at e3; rw [v20] at e4
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e0 e1 e2 e3 e4 e5
  unfold loadDirectory readBytes readWord
  simp only [r1, r2, r3, e0, e1, e2, e3, e4, e5, except_ok_bind]
  have hcu : count.val ≤ Usize.max := by
    have := count.hBounds
    simp only [Usize.max]
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h] at this ⊢ <;> omega
  have hsz' : (bytesOfL S).size = natOff secs 20 := by rw [bytesOfL_size]; exact hlen
  change readEntries _ (bytesOfL S) 20 0 728 88 = _ at hentries
  simp only [formatOf] at hentries
  have hpos : 0 + 8 + 8 + 24 + 8 + 8 + 8 + 8 + 8 + 8 = 88 := rfl
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, formatOf, hsz', show sectionCount = 20 from rfl,
    show headerLen = 728 from rfl, hpos, hentries, except_ok_bind, gt_iff_lt, not_lt.mpr hcu]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hchk
  simp only [streamDir] at c1 c2 c3 c4 c5 c6
  simp only [c1, c2, c3, c4, c5, c6, not_true_eq_false, or_false, ↓reduceIte]
  rfl


/-- The envelope of a finished writer: the bytes it leaves on its sink load, and the directory is
that of the sections it wrote, given the loader's checks on their contents. -/
theorem writer_stream_loads {W : Type} {wi : Kernel.core.io.write.Write W}
    {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink} (hs : SinkFollows wi si abs)
    {count : Usize} {source : U64 × U64} {x : Kernel.flat.writer.Writer W} {done : List (List U8)}
    {cur : List U8} {w : W} (hx : WriterAt abs x done cur)
    {fp : U64} (hfp : _root_.flat.fingerprint = Result.ok fp)
    (h : Kernel.flat.writer.Writer.finish wi si x count source = Result.ok (.Ok w))
    (hchk : DirChecks (streamDir count.val (closedSecs done cur)) (bytesOfL (abs w).bytes)) :
    (abs w).bytes = streamOf fp source (u64of count.val) (closedSecs done cur) ∧
      loadDirectory (formatOf source fp) (bytesOfL (abs w).bytes) =
        .ok (streamDir count.val (closedSecs done cur)) := by
  obtain ⟨hw, h20, hint, hm⟩ := writer_finish_ok hs hx hfp h
  have hb : (abs w).bytes = streamOf fp source (u64of count.val) (closedSecs done cur) := by
    rw [hw]; rfl
  refine ⟨hb, ?_⟩
  rw [hb] at hchk ⊢
  have hlen := streamOf_length fp source (u64of count.val) _ h20
  have hsz : (streamOf fp source (u64of count.val) (closedSecs done cur)).length ≤ Isize.max.toNat := by
    rw [hlen]; exact hm
  have hlt : ∀ i (hi : i < 20), ((closedSecs done cur)[i]'(by omega)).length < 2 ^ 64 := by
    intro i hi
    have hle := natOff_mono (closedSecs done cur) (show i + 1 ≤ 20 by omega)
    rw [natOff_succ _ i (by omega)] at hle
    have hiu : Isize.max.toNat < 2 ^ 64 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Isize.max, Isize.numBits, h]
    simp only [alignUp8, alignDown8] at hle
    rw [← hlen] at hle
    omega
  apply loadDirectory_stream fp source count _ h20 _ hsz hchk
  intro i hi
  have := hint i (by omega)
  rwa [Nat.mod_eq_of_lt (hlt i hi)] at this

end Leap.Image
