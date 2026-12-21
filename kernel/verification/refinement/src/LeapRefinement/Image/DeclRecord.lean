module

public import LeapRefinement.Image.WriterFrame
public import LeapRefinement.Terms.NodeEq

/-!
# The encoder's declaration record reads back as its declaration

`encode_decl_record name d pool` appends to the pool and returns an eight-word record. Over an
image whose `WORDS` and `BYTES` pools hold the returned pool at its bases and whose `DECLS` record
`i` is that record, `decodeDecl` reads key `name` and a row that `declK` turns into `d` at key
`name` (`decl_record_reads`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint Leap.SessionTheory

/-- The pool readings of an image: the words of `WORDS` and the bytes of `BYTES`. -/
structure PoolReads (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8) : Prop where
  words : ∀ off len, off + len ≤ Wd.length → poolWords b dir off len = some ((Wd.drop off).take len)
  bytes : ∀ lo hi len, lo + hi * 2 ^ 32 + len ≤ Bd.length →
    poolBytes b dir lo hi len = some ((Bd.drop (lo + hi * 2 ^ 32)).take len)

def wordsN (l : List U32) : List Nat := l.map (·.val)
def bytesN (l : List U8) : List UInt8 := l.map fun x => UInt8.ofNat x.val

/-- A pool sits in an image's pools at its bases. -/
def PoolIn (Wd : List Nat) (Bd : List UInt8) (p : Kernel.snapshot.encode.Pools) : Prop :=
  wordsN p.words.val <+: Wd.drop p.words_base.val ∧ bytesN p.bytes.val <+: Bd.drop p.bytes_base.val ∧
    p.words_base.val ≤ Wd.length ∧ p.bytes_base.val ≤ Bd.length

/-- A pool that extends another: the same bases, and words and bytes appended. -/
def PoolExt (p q : Kernel.snapshot.encode.Pools) : Prop :=
  q.words_base = p.words_base ∧ q.bytes_base = p.bytes_base ∧ p.words.val <+: q.words.val ∧
    p.bytes.val <+: q.bytes.val

theorem PoolExt.refl (p : Kernel.snapshot.encode.Pools) : PoolExt p p :=
  ⟨rfl, rfl, List.prefix_refl _, List.prefix_refl _⟩

theorem PoolExt.trans {p q r : Kernel.snapshot.encode.Pools} (h : PoolExt p q) (h' : PoolExt q r) :
    PoolExt p r :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem PoolIn.of_ext {Wd : List Nat} {Bd : List UInt8} {p q : Kernel.snapshot.encode.Pools}
    (h : PoolIn Wd Bd q) (hx : PoolExt p q) : PoolIn Wd Bd p := by
  obtain ⟨hw, hb, hpw, hpb⟩ := hx
  refine ⟨?_, ?_, hw ▸ h.2.2.1, hb ▸ h.2.2.2⟩
  · rw [← hw]; exact (List.IsPrefix.map _ hpw).trans h.1
  · rw [← hb]; exact (List.IsPrefix.map _ hpb).trans h.2.1

/-- The words a pool holds from position `a`, read through the image. -/
theorem PoolIn.words {b : ByteArray} {dir : Directory} {Wd : List Nat} {Bd : List UInt8}
    {p : Kernel.snapshot.encode.Pools} (hr : PoolReads b dir Wd Bd) (h : PoolIn Wd Bd p)
    (a n : Nat) (han : a + n ≤ p.words.val.length) :
    poolWords b dir (p.words_base.val + a) n = some (wordsN ((p.words.val.drop a).take n)) := by
  obtain ⟨t, ht⟩ := h.1
  have hbase := h.2.2.1
  have hlen : p.words_base.val + a + n ≤ Wd.length := by
    have := congrArg List.length ht
    rw [List.length_append, List.length_drop] at this
    have hw : (wordsN p.words.val).length = p.words.val.length := by simp [wordsN]
    omega
  rw [hr.words _ _ hlen]
  congr 1
  rw [← List.drop_drop, ← ht,
    List.drop_append_of_le_length (by simp [wordsN]; omega),
    List.take_append_of_le_length (by simp [wordsN]; omega)]
  simp [wordsN, List.map_drop, List.map_take]

theorem PoolIn.bytes {b : ByteArray} {dir : Directory} {Wd : List Nat} {Bd : List UInt8}
    {p : Kernel.snapshot.encode.Pools} (hr : PoolReads b dir Wd Bd) (h : PoolIn Wd Bd p)
    (lo hi a n : Nat) (hoff : lo + hi * 2 ^ 32 = p.bytes_base.val + a) (han : a + n ≤ p.bytes.val.length) :
    poolBytes b dir lo hi n = some (bytesN ((p.bytes.val.drop a).take n)) := by
  obtain ⟨t, ht⟩ := h.2.1
  have hbase := h.2.2.2
  have hlen : lo + hi * 2 ^ 32 + n ≤ Bd.length := by
    have := congrArg List.length ht
    rw [List.length_append, List.length_drop] at this
    have hw : (bytesN p.bytes.val).length = p.bytes.val.length := by simp [bytesN]
    omega
  rw [hr.bytes _ _ _ hlen, hoff]
  congr 1
  rw [← List.drop_drop, ← ht,
    List.drop_append_of_le_length (by simp [bytesN]; omega),
    List.take_append_of_le_length (by simp [bytesN]; omega)]
  simp [bytesN, List.map_drop, List.map_take]

theorem narrow_val {n : Usize} {m : U32} (h : Kernel.snapshot.encode.narrow n = Result.ok m) :
    m.val = n.val := by
  unfold Kernel.snapshot.encode.narrow core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
    core.num.tryFromUScalar at h
  split at h
  · next hle =>
    simp only [Std.bind_ok, core.result.Result.expect] at h
    cases Result.ok_injective h
    have h32 : n.val < 2 ^ 32 := by simp only [UScalar.max, UScalarTy.numBits] at hle; omega
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt h32
  · simp [core.result.Result.expect] at h

theorem extend_val32 {v v' : alloc.vec.Vec U32} {s : Slice U32}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s = Result.ok v') : v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    obtain ⟨s'', hs'', p⟩ := spec_eq_ok (List.clone_spec (l := s.val) (clone := core.clone.CloneU32.clone)
      (fun _ _ => rfl))
    rw [hs'] at hs''
    cases Result.ok_injective hs''
    cases Result.ok_injective h
    simp [p.1]
  · exact absurd h fail_ne_ok

theorem words_pos_val {p : Kernel.snapshot.encode.Pools} {r : U32}
    (h : Kernel.snapshot.encode.Pools.words_pos p = Result.ok r) :
    r.val = p.words_base.val + p.words.val.length := by
  unfold Kernel.snapshot.encode.Pools.words_pos at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hnv := narrow_val hn
  have ho' : p.words_base.checked_add n = o := Result.ok_injective ho
  unfold core.option.Option.expect at h
  have hsp := U32.checked_add_bv_spec p.words_base n
  rw [ho'] at hsp
  cases o with
  | none => simp [ofOption] at h
  | some x =>
    simp only [ofOption] at h
    cases Result.ok_injective h
    rw [hsp.2.1, hnv]; rfl

theorem pools_words {p p' : Kernel.snapshot.encode.Pools} {s : Slice U32} {st n : U32}
    (h : Kernel.snapshot.encode.Pools.impl.words p s = Result.ok ((st, n), p')) :
    st.val = p.words_base.val + p.words.val.length ∧ n.val = s.val.length ∧
      p'.words_base = p.words_base ∧ p'.bytes_base = p.bytes_base ∧ p'.bytes = p.bytes ∧
      p'.words.val = p.words.val ++ s.val ∧ p.words_base.val + p'.words.val.length < 2 ^ 32 := by
  unfold Kernel.snapshot.encode.Pools.impl.words at h
  obtain ⟨st', hst, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  obtain ⟨n', hn, h⟩ := bind_eq_ok h
  have hh := Result.ok_injective h
  simp only [Prod.mk.injEq] at hh
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  have hv' := extend_val32 hv
  have he' := words_pos_val he
  have hlt : e.val < 2 ^ 32 := e.bv.isLt
  have he2 : e.val = p.words_base.val + v.val.length := he'
  refine ⟨words_pos_val hst, by rw [narrow_val hn]; simp, rfl, rfl, rfl, hv', ?_⟩
  change p.words_base.val + v.val.length < 2 ^ 32
  omega


theorem pools_bytes {p p' : Kernel.snapshot.encode.Pools} {s : Slice U8} {a : Std.Array U32 3#usize}
    (h : Kernel.snapshot.encode.Pools.impl.bytes p s = Result.ok (a, p')) :
    ∃ lo hi n, a.val = [lo, hi, n] ∧ lo.val + hi.val * 2 ^ 32 = p.bytes_base.val + p.bytes.val.length ∧
      n.val = s.val.length ∧ p'.words_base = p.words_base ∧ p'.bytes_base = p.bytes_base ∧
      p'.words = p.words ∧ p'.bytes.val = p.bytes.val ++ s.val := by
  unfold Kernel.snapshot.encode.Pools.impl.bytes at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨off, hoff, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
  obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
  have hh := Result.ok_injective h
  simp only [Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 : i1 = UScalar.cast .U64 (alloc.vec.Vec.len p.bytes) := (Result.ok_injective hi1).symm
  have e2 : i2 = UScalar.cast .U32 off := (Result.ok_injective hi2).symm
  have e3 : i3 = UScalar.wrapping_shr_IScalar off 32#i32 := (Result.ok_injective hi3).symm
  have e4 : i4 = UScalar.cast .U32 i3 := (Result.ok_injective hi4).symm
  have ho' : p.bytes_base.checked_add i1 = o := Result.ok_injective ho
  have hsp := U64.checked_add_bv_spec p.bytes_base i1
  rw [ho'] at hsp
  unfold core.option.Option.expect at hoff
  cases o with
  | none => simp [ofOption] at hoff
  | some x =>
    simp only [ofOption] at hoff
    have hxo : x = off := Result.ok_injective hoff
    subst hxo
    have hlt : (alloc.vec.Vec.len p.bytes).val < 2 ^ UScalarTy.Usize.numBits := (alloc.vec.Vec.len p.bytes).bv.isLt
    have hl : (alloc.vec.Vec.len p.bytes).val = p.bytes.val.length := by simp
    have hi1v : i1.val = p.bytes.val.length := by
      rw [e1, UScalar.cast_val_eq, ← hl]
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at hlt ⊢ <;> omega
    have hxv : x.val = p.bytes_base.val + p.bytes.val.length := by rw [hsp.2.1, hi1v]
    have hx64 : x.val < 2 ^ 64 := x.bv.isLt
    refine ⟨i2, i4, i6, rfl, ?_, by rw [narrow_val hi6]; simp, rfl, rfl, rfl, extend_val hv⟩
    rw [e2, e4, e3, UScalar.cast_val_eq, UScalar.cast_val_eq]
    change x.val % 2 ^ 32 + (x.bv.ushiftRight (32 % 64)).toNat % 2 ^ 32 * 2 ^ 32 = _
    rw [show x.bv.ushiftRight (32 % 64) = x.bv >>> 32 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, ← hxv]
    change x.val % 2 ^ 32 + x.val / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 = x.val
    omega

theorem fromBool_val (b : Bool) : (UScalar.cast_fromBool .U32 b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem flags_val (u q : Bool) :
    (UScalar.cast_fromBool .U32 u ||| UScalar.wrapping_shl_IScalar (UScalar.cast_fromBool .U32 q) 1#i32).val =
      (if u then 1 else 0) + 2 * (if q then 1 else 0) := by
  cases u <;> cases q <;> rfl

theorem u32?_val (x : U32) : u32? x.val = some x := by
  unfold u32?
  rw [dite_eq_left (show x.val < 2 ^ 32 from x.bv.isLt)]
  rfl

theorem usize?_val (x : Usize) : usize? x.val = some x := by
  unfold usize?
  rw [dite_eq_left (show x.val < 2 ^ UScalarTy.Usize.numBits from x.bv.isLt)]
  rfl

theorem usize?_narrow {n : Usize} {m : U32} (h : Kernel.snapshot.encode.narrow n = Result.ok m) :
    usize? m.val = some n := by
  rw [narrow_val h]; exact usize?_val n

theorem record_mapM_some {α β : Type} {g : α → Option β} {f : α → β} :
    ∀ (l : List α), (∀ x ∈ l, g x = some (f x)) → l.mapM g = some (l.map f)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), record_mapM_some l (fun y hy => h y (by simp [hy]))]
    rfl

theorem mapM_u32? : ∀ l : List U32, (l.map (·.val)).mapM u32? = some l
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.mapM_cons, u32?_val, mapM_u32? l]; rfl

theorem vec?_val {α : Type} (v : alloc.vec.Vec α) : vec? v.val = some v := by
  unfold vec?
  rw [dite_eq_left v.property]
  exact congrArg some ((alloc.vec.Vec.eq_iff _ _).mpr (by simp))

theorem u32Vec?_val (v : alloc.vec.Vec U32) : u32Vec? (wordsN v.val) = some v := by
  unfold u32Vec? wordsN
  rw [mapM_u32?]
  exact vec?_val v


/-- The pool words of a recursor's rules, three per rule. -/
def ruleWords (rs : List Kernel.env.Rule) : List Nat :=
  rs.flatMap fun r => [r.ctor.val, r.nfields.val, r.rhs.val]

theorem decl_record_loop {nm : U32} {d : Kernel.env.Decl} {ps nps : U32}
    {params indices motives minors : Usize} {rules : alloc.vec.Vec Kernel.env.Rule} {k : Bool}
    {induct offset : U32} :
    ∀ (iter : core.slice.iter.Iter Kernel.env.Rule) (pool : Kernel.snapshot.encode.Pools) d2 pool3,
      Kernel.snapshot.encode.encode_decl_record_loop iter nm d pool ps nps params indices motives minors
        rules k induct offset = Result.ok (d2, pool3) →
      d2 = d ∧ pool3.words_base = pool.words_base ∧ pool3.bytes_base = pool.bytes_base ∧
        pool3.bytes = pool.bytes ∧ pool.words.val <+: pool3.words.val ∧
        wordsN pool3.words.val = wordsN pool.words.val ++ ruleWords (iter.slice.val.drop iter.i) ∧
        ∀ r ∈ iter.slice.val.drop iter.i, r.nfields.val < 2 ^ 32 := by
  partial_induct Kernel.snapshot.encode.encode_decl_record_loop
  intro f ih iter pool d2 pool3 h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · next hlt =>
    have hh := Result.ok_injective hn
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨hd, hwb, hbb, hby, hpre, hw, hnf⟩ := ih _ _ _ _ h
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    rw [show iter.slice.val[iter.i] = iter.slice[iter.i] from rfl] at hdrop
    have hsv : s.val = [iter.slice[iter.i].ctor, i, iter.slice[iter.i].rhs] := by
      rw [← Result.ok_injective hs]; rfl
    have hv' := extend_val32 hv
    have hiv := narrow_val hi
    have hi32 : i.val < 2 ^ 32 := i.bv.isLt
    refine ⟨hd, hwb, hbb, hby, ?_, ?_, ?_⟩
    · have : pool.words.val <+: v.val := by rw [hv']; exact List.prefix_append _ _
      exact this.trans hpre
    · rw [hw]
      change wordsN v.val ++ ruleWords (iter.slice.val.drop (iter.i + 1)) = _
      rw [hv', hdrop, hsv]
      simp only [wordsN, ruleWords, hiv, List.map_append, List.map_cons, List.map_nil, List.flatMap_cons,
        List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · rw [hdrop]
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact lt_of_eq_of_lt hiv.symm hi32
      · exact hnf r hr
  · next hge =>
    have hh := Result.ok_injective hn
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hge' : iter.slice.val.length ≤ iter.i := by
      have : ¬ iter.i < iter.slice.val.length := by simpa [Slice.len] using hge
      omega
    simp [List.drop_eq_nil_of_le hge', ruleWords]


theorem ruleWords_get : ∀ (rs : List Kernel.env.Rule) (k : Nat) (hk : k < rs.length),
    (ruleWords rs)[3 * k]? = some rs[k].ctor.val ∧ (ruleWords rs)[3 * k + 1]? = some rs[k].nfields.val ∧
      (ruleWords rs)[3 * k + 2]? = some rs[k].rhs.val
  | [], _, hk => absurd hk (by simp)
  | r :: rs, 0, _ => by simp [ruleWords]
  | r :: rs, k + 1, hk => by
    have hc : ruleWords (r :: rs) = r.ctor.val :: r.nfields.val :: r.rhs.val :: ruleWords rs := by
      simp [ruleWords]
    obtain ⟨h0, h1, h2⟩ := ruleWords_get rs k (by simpa using hk)
    rw [hc, show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, show 3 * k + 1 + 1 + 1 + 1 = 3 * k + 1 + 1 + 1 + 1 from rfl,
      show 3 * k + 1 + 1 + 1 + 2 = 3 * k + 2 + 1 + 1 + 1 by omega]
    simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
    exact ⟨h0, h1, h2⟩

theorem ruleWords_length (rs : List Kernel.env.Rule) : (ruleWords rs).length = 3 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ruleWords] at ih ⊢; omega

/-- The rules a recursor payload decodes to, as kernel rules. -/
theorem rules_read (rs : List Kernel.env.Rule) :
    ((List.range rs.length).mapM fun k => do
      pure (⟨← idx (ruleWords rs) (3 * k), ← idx (ruleWords rs) (3 * k + 1),
        ← idx (ruleWords rs) (3 * k + 2)⟩ : RuleView Nat)) =
      some (rs.map fun r => (⟨r.ctor.val, r.nfields.val, r.rhs.val⟩ : RuleView Nat)) := by
  rw [record_mapM_some (f := fun k => if h : k < rs.length then
      (⟨rs[k].ctor.val, rs[k].nfields.val, rs[k].rhs.val⟩ : RuleView Nat) else ⟨0, 0, 0⟩)]
  · congr 1
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp at h1
    simp [h1]
  · intro k hk
    have hk' : k < rs.length := by simpa using hk
    obtain ⟨h0, h1, h2⟩ := ruleWords_get rs k hk'
    simp [idx, h0, h1, h2, hk']

theorem rules_kernel (rs : List Kernel.env.Rule) :
    (rs.map fun r => (⟨r.ctor.val, r.nfields.val, r.rhs.val⟩ : RuleView Nat)).mapM (fun r =>
      (u32? r.ctor).bind fun c => (usize? r.nfields).bind fun nf => (u32? r.rhs).bind fun rhs =>
        pure ({ ctor := c, nfields := nf, rhs := rhs } : Kernel.env.Rule)) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.mapM_cons, ih]
    simp [u32?_val, usize?_val]

theorem mid_slice {α : Type} (A B C : List α) : ((A ++ B ++ C).drop A.length).take B.length = B := by
  simp


theorem utf8_strOfString {str : String} {s2 : Slice U8} (h : StdModel.strOfString str = Result.ok s2) :
    utf8 (bytesN s2.val) = some str := by
  unfold StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    have hb : bytesN (Slice.from (str.toByteArray.toList.map fun b =>
        U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)) (by assumption)).val =
        str.toByteArray.data.toList := by
      rw [Slice.from_val, ← Leap.Refinement.Terms.byteArray_toList_eq_data_toList]
      simp [bytesN, Function.comp_def]
    rw [hb]
    unfold utf8 String.fromUTF8?
    rw [show ByteArray.mk str.toByteArray.data.toList.toArray = str.toByteArray by simp]
    rw [dite_eq_left str.isValidUTF8]
    simp
  · exact absurd h fail_ne_ok

theorem to_vec_val {s : Slice U32} {v : alloc.vec.Vec U32}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU32 s = Result.ok v) : v.val = s.val := by
  unfold alloc.slice.Slice.to_vec at h
  obtain ⟨s', hs', h⟩ := bind_eq_ok h
  unfold Slice.clone at hs'
  obtain ⟨l, hl, hs'⟩ := bind_eq_ok hs'
  obtain ⟨l2, hl2, p⟩ := spec_eq_ok (List.clone_spec (l := s.val) (clone := core.clone.CloneU32.clone)
    (fun _ _ => rfl))
  rw [hl] at hl2
  cases Result.ok_injective hl2
  cases Result.ok_injective hs'
  cases Result.ok_injective h
  simp [p.1]; rfl



theorem push_val32 {v v' : alloc.vec.Vec U32} {x : U32} (h : alloc.vec.Vec.push v x = Result.ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp
  · exact absurd h (by simp)

theorem shr128_val (x : U128) (s : I32) (k : Nat) (hs : s.bv.toNat = k) (hk : k < 128) :
    (UScalar.wrapping_shr_IScalar x s).val = x.val / 2 ^ k := by
  change (x.bv >>> (s.bv.toNat % 128)).toNat = x.val / 2 ^ k
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs, Nat.mod_eq_of_lt hk]
  rfl

theorem foldl4 {α β : Type} (g : β → α → β) (z : β) (a b c d : α) :
    [a, b, c, d].foldl g z = g (g (g (g z a) b) c) d := rfl

theorem fp_fold (F : Nat) (hF : F < 2 ^ 128) :
    [F / 2 ^ 96 % 2 ^ 32, F / 2 ^ 64 % 2 ^ 32, F / 2 ^ 32 % 2 ^ 32, F % 2 ^ 32].foldl
      (fun f w => (f * 2 ^ 32 + w) % 2 ^ 128) 0 = F := by
  have p64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]
  have p96 : (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 := by rw [← Nat.pow_add]
  have p128 : (2 : Nat) ^ 128 = 2 ^ 96 * 2 ^ 32 := by rw [← Nat.pow_add]
  have d64 : F / 2 ^ 64 = F / 2 ^ 32 / 2 ^ 32 := by rw [p64, Nat.div_div_eq_div_mul]
  have d96 : F / 2 ^ 96 = F / 2 ^ 64 / 2 ^ 32 := by rw [p96, Nat.div_div_eq_div_mul]
  have hq : F / 2 ^ 96 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 96), Nat.mul_comm, ← p128]; exact hF
  have e1 : F / 2 ^ 32 * 2 ^ 32 + F % 2 ^ 32 = F := Nat.div_add_mod' F (2 ^ 32)
  have e2 : F / 2 ^ 64 * 2 ^ 32 + F / 2 ^ 32 % 2 ^ 32 = F / 2 ^ 32 := by
    rw [d64]; exact Nat.div_add_mod' (F / 2 ^ 32) (2 ^ 32)
  have e3 : F / 2 ^ 96 * 2 ^ 32 + F / 2 ^ 64 % 2 ^ 32 = F / 2 ^ 64 := by
    rw [d96]; exact Nat.div_add_mod' (F / 2 ^ 64) (2 ^ 32)
  have b0 : F / 2 ^ 96 < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hF
  have b1 : F / 2 ^ 64 < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hF
  have b2 : F / 2 ^ 32 < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hF
  rw [foldl4]
  rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt b0, e3, Nat.mod_eq_of_lt b1, e2, Nat.mod_eq_of_lt b2, e1,
    Nat.mod_eq_of_lt hF]

theorem u128?_val (x : U128) : u128? x.val = some x := by
  unfold u128?
  rw [dite_eq_left (show x.val < 2 ^ 128 from x.bv.isLt)]
  rfl

/-! ### Reading back kind payloads and identity suffixes -/

theorem bind_some_of {α β : Type} {x : Option α} {f : α → Option β} {a : α} {v : β}
    (hx : x = some a) (hf : f a = some v) : (x >>= f) = some v := by
  rw [hx]; exact hf

theorem decodeKind_quot {b : ByteArray} {d : Directory} {tag x y z : Nat} {q : List Nat} {bs : List UInt8}
    {s : String} (htag : tag = 6) (hb : poolBytes b d x y z = some bs) (hu : utf8 bs = some s) :
    decodeKind b d tag (x :: y :: z :: q) = some (.quotient s) := by
  unfold decodeKind
  split
  all_goals try (first | omega | exact absurd htag (by assumption))
  exact bind_some_of rfl (bind_some_of rfl (bind_some_of rfl (bind_some_of hb (bind_some_of hu rfl))))

theorem decodeKind_former {b : ByteArray} {d : Directory}
    {tag a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat}
    {q cs al : List Nat} (htag : tag = 3)
    (h2 : a2 ≤ 1) (h10 : a10 ≤ 1) (h11 : a11 ≤ 1) (h12 : a12 ≤ 1) (h13 : a13 ≤ 1) (h14 : a14 ≤ 1)
    (hc : poolWords b d a3 a4 = some cs)
    (ha : poolWords b d a5 a6 = some al) :
    decodeKind b d tag (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: q) =
      some (.former a0 a1 cs (a2 ≠ 0) a7 al a8 a9 (a10 ≠ 0) (a11 ≠ 0) (a12 ≠ 0) (a13 ≠ 0) (a14 ≠ 0)) := by
  unfold decodeKind
  split
  all_goals try (first | omega | exact absurd htag (by assumption))
  have n2 : ¬ a2 > 1 := by omega
  have n10 : ¬ a10 > 1 := by omega
  have n11 : ¬ a11 > 1 := by omega
  have n12 : ¬ a12 > 1 := by omega
  have n13 : ¬ a13 > 1 := by omega
  have n14 : ¬ a14 > 1 := by omega
  simp only [idx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_eq_bind, Option.bind_some,
    n2, n10, n11, n12, n13, n14, ite_false, hc, ha]
  rfl

theorem decodeKind_rec {b : ByteArray} {d : Directory} {tag a0 a1 a2 a3 a4 a5 a6 a7 : Nat}
    {q ws : List Nat} {rules : List (RuleView Nat)} (htag : tag = 5) (hn : a7 * 3 < 2 ^ 32)
    (hw : poolWords b d a6 (a7 * 3) = some ws)
    (hr : ((List.range a7).mapM fun k => do
      pure (⟨← idx ws (3 * k), ← idx ws (3 * k + 1), ← idx ws (3 * k + 2)⟩ : RuleView Nat)) = some rules) :
    decodeKind b d tag (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: q) =
      some (.recursor a0 a1 a2 a3 rules (a4 ≠ 0) a5) := by
  have hn' : ¬ (a7 * 3 ≥ 2 ^ 32) := by omega
  simp only [idx, Option.bind_eq_bind] at hr
  unfold decodeKind
  split
  all_goals try (first | omega | exact absurd htag (by assumption))
  simp only [idx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_eq_bind, Option.bind_some,
    hn', ite_false, hw, hr]
  rfl


section identity
variable {b : ByteArray} {d : Directory} {k : Nat} {q : List Nat}

theorem decodeIdentity_none (hk : k = 0) : decodeIdentity b d (k :: q) = some none := by
  subst k
  rfl

theorem decodeIdentity_body {v : Nat} {th : Bool} (hk : k = if th then 2 else 1) :
    decodeIdentity b d (k :: v :: q) = some (some (.body v th)) := by
  subst k
  cases th <;> rfl

theorem decodeIdentity_theorem {w0 w1 w2 w3 : Nat} (hk : k = 5) :
    decodeIdentity b d (k :: w0 :: w1 :: w2 :: w3 :: q) =
      some (some (.theoremHash ([w0, w1, w2, w3].foldl (fun f w => (f * 2 ^ 32 + w) % 2 ^ 128) 0))) := by
  subst k
  rfl

theorem decodeIdentity_former {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat} {cs al : List Nat}
    (hk : k = 3)
    (h4 : a4 ≤ 1) (h9 : a9 ≤ 1) (h10 : a10 ≤ 1) (h11 : a11 ≤ 1) (h12 : a12 ≤ 1) (h13 : a13 ≤ 1) (h14 : a14 ≤ 1)
    (hc : poolWords b d a5 a6 = some cs) (ha : poolWords b d a7 a8 = some al) :
    decodeIdentity b d (k :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: q) =
      some (some (.former a1 a2 cs al a3 (a4 ≠ 0) (a9 ≠ 0) (a10 ≠ 0) (a11 ≠ 0) (a12 ≠ 0) (a13 ≠ 0) (a14 ≠ 0))) := by
  subst k
  have n4 : ¬ a4 > 1 := by omega
  have n9 : ¬ a9 > 1 := by omega
  have n10 : ¬ a10 > 1 := by omega
  have n11 : ¬ a11 > 1 := by omega
  have n12 : ¬ a12 > 1 := by omega
  have n13 : ¬ a13 > 1 := by omega
  have n14 : ¬ a14 > 1 := by omega
  simp only [decodeIdentity, idx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_eq_bind,
    Option.bind_some, n4, n9, n10, n11, n12, n13, n14, ite_false, hc, ha]
  rfl

theorem decodeIdentity_ctor {a1 a2 a3 a4 : Nat} (hk : k = 4) :
    decodeIdentity b d (k :: a1 :: a2 :: a3 :: a4 :: q) = some (some (.ctor a1 a2 a3 (a4 ≠ 0))) := by
  subst k
  rfl

end identity

theorem flag_bits_dec (u p : Bool) :
    decide (((if u then 1 else 0) + 2 * (if p then 1 else 0)) % 2 = 1) = u ∧
      decide (((if u then 1 else 0) + 2 * (if p then 1 else 0)) / 2 % 2 = 1) = p ∧
      ((if u then 1 else 0) + 2 * (if p then 1 else 0)) / 4 = 0 := by
  cases u <;> cases p <;> decide

/-- `decodeDecl` over a record and its pool readings. -/
theorem decodeDecl_of {b : ByteArray} {d : Directory} {i a0 a1 a2 a3 a4 a5 a6 a7 : Nat} {p ps : List Nat}
    {kv : KindView Nat} {iv : Option (IdentityView Nat)}
    (hr : record b d DECLS 8 i = some [a0, a1, a2, a3, a4, a5, a6, a7])
    (hp : poolWords b d a6 a7 = some p) (hk : decodeKind b d a4 p = some kv)
    (hpre : identityPrefix a4 ≤ p.length) (hi : decodeIdentity b d (p.drop (identityPrefix a4)) = some iv)
    (hf : a5 / 4 = 0) (hps : poolWords b d a1 a2 = some ps) :
    decodeDecl b d i = some (a0, RowView.mk ⟨a0, ps, a3⟩ kv (decide (a5 % 2 = 1)) (decide (a5 / 2 % 2 = 1)) iv) := by
  refine bind_some_of hr ?_
  change (poolWords b d a6 a7 >>= fun payload =>
    decodeKind b d a4 payload >>= fun kind =>
      if identityPrefix a4 > payload.length then none else
        decodeIdentity b d (payload.drop (identityPrefix a4)) >>= fun identity =>
          if a5 / 4 ≠ 0 then none else
            poolWords b d a1 a2 >>= fun params =>
              some (a0, RowView.mk ⟨a0, params, a3⟩ kind (decide (a5 % 2 = 1))
                (decide (a5 / 2 % 2 = 1)) identity)) = _
  refine bind_some_of hp (bind_some_of hk ?_)
  rw [ite_eq_right (Nat.not_lt.mpr hpre)]
  refine bind_some_of hi ?_
  rw [ite_eq_right (not_ne_iff.mpr hf)]
  exact bind_some_of hps rfl


/-- `declK` of a row read back from an encoded declaration. -/
theorem declK_of {nm : U32} {d : Kernel.env.Decl} {ps : List Nat} {kv : KindView Nat}
    {iv : Option (IdentityView Nat)} {flags : Nat}
    (hps : ps = wordsN d.params.val) (hk : kindK kv = some d.kind)
    (hf : flags = (if d.unsafe_ then 1 else 0) + 2 * (if d.partial then 1 else 0))
    (hi : (match iv with | none => some none | some j => (identityK j).map some) = some d.identity) :
    declK (RowView.mk ⟨nm.val, ps, d.ty.val⟩ kv (decide (flags % 2 = 1)) (decide (flags / 2 % 2 = 1)) iv) =
      some { d with «name» := nm } := by
  obtain ⟨hu, hpa, -⟩ := flag_bits_dec d.unsafe_ d.partial
  subst hf hps
  rcases d with ⟨dn, dp, dty, dk, du, dpar, did⟩
  cases iv with
  | none =>
    simp only [Option.some.injEq] at hi
    subst hi
    simp only [declK, u32?_val, u32Vec?_val, hk, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hu, hpa]
  | some j =>
    cases hj : identityK j with
    | none => simp [hj] at hi
    | some x =>
      simp only [hj, Option.map_some, Option.some.injEq] at hi
      subst hi
      simp only [declK, hj, u32?_val, u32Vec?_val, hk, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        hu, hpa]

private noncomputable def finishDeclRecord (nm : U32) (d : Kernel.env.Decl) (ps nps kind : U32)
    (payload : alloc.vec.Vec U32) (pool : Kernel.snapshot.encode.Pools) :
    Result (Std.Array U32 8#usize × Kernel.snapshot.encode.Pools) := do
  let ((offset, n), pool') ← Kernel.snapshot.encode.Pools.impl.words pool (alloc.vec.Vec.deref payload)
  let unsafeFlag ← lift (UScalar.cast_fromBool .U32 d.unsafe_)
  let partialFlag ← lift (UScalar.cast_fromBool .U32 d.partial)
  let partialBit ← lift (Std.UScalar.wrapping_shl_IScalar partialFlag 1#i32)
  let flags ← lift (unsafeFlag ||| partialBit)
  .ok (Std.Array.make 8#usize ([ nm, ps, nps, d.ty, kind, flags, offset, n]), pool')

/-- The identity match of `encode_decl_record`, with the common record write factored out. -/
private noncomputable def encodeDeclIdentity (nm : U32) (d : Kernel.env.Decl) (ps nps kind : U32)
    (payload : alloc.vec.Vec U32) (pool2 : Kernel.snapshot.encode.Pools)
    (o : Option Kernel.env.Identity) :
    Result (Std.Array U32 8#usize × Kernel.snapshot.encode.Pools) := do
  match o with
  | none =>
    let payload1 ← alloc.vec.Vec.push payload 0#u32
    finishDeclRecord nm d ps nps kind payload1 pool2
  | some i =>
    match i with
    | Kernel.env.Identity.Body value «theorem» =>
      if «theorem»
      then
        let s1 ← lift (Std.Array.to_slice (Std.Array.make 2#usize ([ 2#u32, value ])))
        let payload1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU32 payload s1
        finishDeclRecord nm d ps nps kind payload1 pool2
      else
        let s1 ← lift (Std.Array.to_slice (Std.Array.make 2#usize ([ 1#u32, value ])))
        let payload1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU32 payload s1
        finishDeclRecord nm d ps nps kind payload1 pool2
    | Kernel.env.Identity.Theorem fingerprint =>
      let i1 ← Shared0U128.Insts.CoreOpsBitShrI32U128.shr fingerprint 96#i32
      let i2 ← lift (UScalar.cast .U32 i1)
      let i3 ← Shared0U128.Insts.CoreOpsBitShrI32U128.shr fingerprint 64#i32
      let i4 ← lift (UScalar.cast .U32 i3)
      let i5 ← Shared0U128.Insts.CoreOpsBitShrI32U128.shr fingerprint 32#i32
      let i6 ← lift (UScalar.cast .U32 i5)
      let i7 ← lift (UScalar.cast .U32 fingerprint)
      let s1 ←
        lift (Std.Array.to_slice (Std.Array.make 5#usize ([ 5#u32, i2, i4, i6, i7 ])))
      let payload1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU32 payload s1
      finishDeclRecord nm d ps nps kind payload1 pool2
    | Kernel.env.Identity.Inductive params indices ctors all nested recursive
      unsafe_ is_impredicative is_k has_projections has_eta has_large_elim =>
      let s1 := alloc.vec.Vec.deref ctors
      let ((cs, ncs), pool3) ← Kernel.snapshot.encode.Pools.impl.words pool2 s1
      let s2 := alloc.vec.Vec.deref all
      let ((all1, nall), pool4) ← Kernel.snapshot.encode.Pools.impl.words pool3 s2
      let i1 ← Kernel.snapshot.encode.narrow params
      let i2 ← Kernel.snapshot.encode.narrow indices
      let i3 ← Kernel.snapshot.encode.narrow nested
      let i4 ← lift (UScalar.cast_fromBool .U32 recursive)
      let i5 ← lift (UScalar.cast_fromBool .U32 unsafe_)
      let i6 ← lift (UScalar.cast_fromBool .U32 is_impredicative)
      let i7 ← lift (UScalar.cast_fromBool .U32 is_k)
      let i8 ← lift (UScalar.cast_fromBool .U32 has_projections)
      let i9 ← lift (UScalar.cast_fromBool .U32 has_eta)
      let i10 ← lift (UScalar.cast_fromBool .U32 has_large_elim)
      let s3 ←
        lift (Std.Array.to_slice
          (Std.Array.make 15#usize ([
            3#u32, i1, i2, i3, i4, cs, ncs, all1, nall, i5, i6, i7, i8, i9, i10
            ])))
      let payload1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU32 payload s3
      finishDeclRecord nm d ps nps kind payload1 pool4
    | Kernel.env.Identity.Constructor induct params fields unsafe_ =>
      let i1 ← Kernel.snapshot.encode.narrow params
      let i2 ← Kernel.snapshot.encode.narrow fields
      let i3 ← lift (UScalar.cast_fromBool .U32 unsafe_)
      let s1 ←
        lift (Std.Array.to_slice
          (Std.Array.make 5#usize ([ 4#u32, induct, i1, i2, i3 ])))
      let payload1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU32 payload s1
      finishDeclRecord nm d ps nps kind payload1 pool2

private theorem finish_decl_record {nm ps nps kind : U32} {d : Kernel.env.Decl}
    {payload : alloc.vec.Vec U32} {pool pool' : Kernel.snapshot.encode.Pools}
    {rec : Std.Array U32 8#usize}
    (h : finishDeclRecord nm d ps nps kind payload pool = .ok (rec, pool')) :
    ∃ (offset n flags : U32),
      rec.val = [nm, ps, nps, d.ty, kind, flags, offset, n] ∧
      flags.val = (if d.unsafe_ then 1 else 0) + 2 * (if d.partial then 1 else 0) ∧
      PoolExt pool pool' ∧ pool'.words.val = pool.words.val ++ payload.val ∧
      offset.val = pool.words_base.val + pool.words.val.length ∧ n.val = payload.val.length := by
  unfold finishDeclRecord at h
  obtain ⟨⟨⟨offset, n⟩, written⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨f0, hf0, h⟩ := bind_eq_ok h
  obtain ⟨f1, hf1, h⟩ := bind_eq_ok h
  obtain ⟨f2, hf2, h⟩ := bind_eq_ok h
  obtain ⟨flags, hflags, h⟩ := bind_eq_ok h
  have hh := Result.ok_injective h
  simp only [Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have hfl : flags.val = (if d.unsafe_ then 1 else 0) + 2 * (if d.partial then 1 else 0) := by
    rw [← Result.ok_injective hflags, ← Result.ok_injective hf2, ← Result.ok_injective hf1,
      ← Result.ok_injective hf0]
    exact flags_val d.unsafe_ d.partial
  obtain ⟨hoff, hn, hwb, hbb, hby, hwd, -⟩ := pools_words hw
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hwd hn
  exact ⟨offset, n, flags, rfl, hfl, ⟨hwb, hbb, by rw [hwd]; exact List.prefix_append _ _, by simp [hby]⟩,
    hwd, hoff, hn⟩

private theorem decl_record_identity {nm ps nps kind : U32} {d : Kernel.env.Decl}
    {payload : alloc.vec.Vec U32} {pool2 pool' : Kernel.snapshot.encode.Pools}
    {rec : Std.Array U32 8#usize}
    (h : encodeDeclIdentity nm d ps nps kind payload pool2 d.identity = .ok (rec, pool')) :
    ∃ (mid idw : List U32) (payload2 n flags : U32),
    rec.val = [nm, ps, nps, d.ty, kind, flags, payload2, n] ∧
    flags.val = (if d.unsafe_ then 1 else 0) + 2 * (if d.partial then 1 else 0) ∧
    PoolExt pool2 pool' ∧ pool'.words.val = pool2.words.val ++ mid ++ (payload.val ++ idw) ∧
    payload2.val = pool2.words_base.val + (pool2.words.val ++ mid).length ∧
    n.val = (payload.val ++ idw).length ∧
    ∀ b dir Wd Bd, PoolReads b dir Wd Bd → PoolIn Wd Bd pool' →
      ∃ iv, decodeIdentity b dir (wordsN idw) = some iv ∧
        (match iv with | none => some none | some j => (identityK j).map some) = some d.identity := by
  have hdv : ∀ v : alloc.vec.Vec U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by
    simp [alloc.vec.Vec.deref, Slice.from_val]
  unfold encodeDeclIdentity at h
  rcases d with ⟨dn, dp, dty, dk, du, dpar, did⟩
  cases did with
  | none =>
    obtain ⟨payload1, hp1, h⟩ := bind_eq_ok h
    obtain ⟨payload2, n, flags, hrec, hfl, hext, hwd, hp2, hn2⟩ := finish_decl_record h
    have hp1' := push_val32 hp1
    refine ⟨[], [0#u32], payload2, n, flags, hrec, hfl, hext,
      by rw [hwd, hp1']; simp, by rw [hp2]; simp, by rw [hn2, hp1'],
      fun _ _ _ _ _ _ => ⟨none, decodeIdentity_none rfl, rfl⟩⟩
  | some idn =>
    cases idn with
    | Body v th =>
      cases th with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨payload1, hp1, h⟩ := bind_eq_ok h
        obtain ⟨payload2, n, flags, hrec, hfl, hext, hwd, hp2, hn2⟩ := finish_decl_record h
        have hp1' := extend_val32 hp1
        rw [← Result.ok_injective hs1] at hp1'
        refine ⟨[], [1#u32, v], payload2, n, flags, hrec, hfl, hext,
          by rw [hwd, hp1']; simp, by rw [hp2]; simp, by rw [hn2, hp1']; rfl,
          fun _ _ _ _ _ _ => ⟨_, decodeIdentity_body (th := false) rfl, ?_⟩⟩
        simp only [identityK, u32?_val, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨payload1, hp1, h⟩ := bind_eq_ok h
        obtain ⟨payload2, n, flags, hrec, hfl, hext, hwd, hp2, hn2⟩ := finish_decl_record h
        have hp1' := extend_val32 hp1
        rw [← Result.ok_injective hs1] at hp1'
        refine ⟨[], [2#u32, v], payload2, n, flags, hrec, hfl, hext,
          by rw [hwd, hp1']; simp, by rw [hp2]; simp, by rw [hn2, hp1']; rfl,
          fun _ _ _ _ _ _ => ⟨_, decodeIdentity_body (th := true) rfl, ?_⟩⟩
        simp only [identityK, u32?_val, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
    | Theorem fp =>
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
      obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
      obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨payload1, hp1, h⟩ := bind_eq_ok h
      obtain ⟨payload2, n, flags, hrec, hfl, hext, hwd, hp2, hn2⟩ := finish_decl_record h
      have hp1' := extend_val32 hp1
      rw [← Result.ok_injective hs1] at hp1'
      simp only [Shared0U128.Insts.CoreOpsBitShrI32U128.shr] at hi1 hi3 hi5
      have v2 : i2.val = fp.val / 2 ^ 96 % 2 ^ 32 := by
        rw [← Result.ok_injective hi2, UScalar.cast_val_eq, ← Result.ok_injective hi1,
          shr128_val fp _ 96 rfl (by omega)]; rfl
      have v4 : i4.val = fp.val / 2 ^ 64 % 2 ^ 32 := by
        rw [← Result.ok_injective hi4, UScalar.cast_val_eq, ← Result.ok_injective hi3,
          shr128_val fp _ 64 rfl (by omega)]; rfl
      have v6 : i6.val = fp.val / 2 ^ 32 % 2 ^ 32 := by
        rw [← Result.ok_injective hi6, UScalar.cast_val_eq, ← Result.ok_injective hi5,
          shr128_val fp _ 32 rfl (by omega)]; rfl
      have v7 : i7.val = fp.val % 2 ^ 32 := by
        rw [← Result.ok_injective hi7, UScalar.cast_val_eq]; rfl
      have hF : fp.val < 2 ^ 128 := fp.bv.isLt
      refine ⟨[], [5#u32, i2, i4, i6, i7], payload2, n, flags, hrec, hfl, hext, by rw [hwd, hp1']; simp,
        by rw [hp2]; simp, by rw [hn2, hp1']; rfl, fun _ _ _ _ _ _ => ⟨_, decodeIdentity_theorem rfl, ?_⟩⟩
      change ((identityK (.theoremHash ([i2.val, i4.val, i6.val, i7.val].foldl
        (fun f w => (f * 2 ^ 32 + w) % 2 ^ 128) 0))).map some) = some (some (.Theorem fp))
      rw [v2, v4, v6, v7, fp_fold fp.val hF]
      simp only [identityK, u128?_val, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
    | Inductive iparams iindices ictors iall inested irec iuns iimp iisk iproj ieta ilarge =>
      obtain ⟨⟨⟨cs, ncs⟩, pool3⟩, hw3, h⟩ := bind_eq_ok h
      obtain ⟨⟨⟨all1, nall⟩, pool4⟩, hw4, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
      obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
      obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
      obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
      obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
      obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
      obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
      obtain ⟨payload1, hp1, h⟩ := bind_eq_ok h
      obtain ⟨payload2, n, flags, hrec, hfl, hext, hwd, hp2, hn2⟩ := finish_decl_record h
      obtain ⟨hcs, hncs, hb3, hbb3, hby3, hwd3, -⟩ := pools_words hw3
      obtain ⟨hall, hnall, hb4, hbb4, hby4, hwd4, -⟩ := pools_words hw4
      have hp1' := extend_val32 hp1
      rw [hdv] at hwd3 hncs hwd4 hnall
      rw [← Result.ok_injective hs3] at hp1'
      have e4 : i4 = UScalar.cast_fromBool .U32 irec := (Result.ok_injective hi4).symm
      have e5 : i5 = UScalar.cast_fromBool .U32 iuns := (Result.ok_injective hi5).symm
      have e6 : i6 = UScalar.cast_fromBool .U32 iimp := (Result.ok_injective hi6).symm
      have e7 : i7 = UScalar.cast_fromBool .U32 iisk := (Result.ok_injective hi7).symm
      have e8 : i8 = UScalar.cast_fromBool .U32 iproj := (Result.ok_injective hi8).symm
      have e9 : i9 = UScalar.cast_fromBool .U32 ieta := (Result.ok_injective hi9).symm
      have e10 : i10 = UScalar.cast_fromBool .U32 ilarge := (Result.ok_injective hi10).symm
      have hext23 : PoolExt pool2 pool3 :=
        ⟨hb3, hbb3, by rw [hwd3]; exact List.prefix_append _ _, by rw [hby3]⟩
      have hext34 : PoolExt pool2 pool' :=
        hext23.trans (PoolExt.trans ⟨hb4, hbb4, by rw [hwd4]; exact List.prefix_append _ _, by rw [hby4]⟩ hext)
      refine ⟨ictors.val ++ iall.val, [3#u32, i1, i2, i3, i4, cs, ncs, all1, nall, i5, i6, i7, i8, i9, i10],
        payload2, n, flags,
        hrec, hfl, hext34, by rw [hwd, hwd4, hwd3, hp1']; simp,
        by rw [hp2, hwd4, hwd3, hb4, hb3]; simp, by rw [hn2, hp1']; rfl, fun b dir Wd Bd hr hin => ?_⟩
      have hwd5 : pool'.words.val = pool2.words.val ++ ictors.val ++ iall.val ++ payload1.val := by
        rw [hwd, hwd4, hwd3]
      have hc := PoolIn.words hr hin pool2.words.val.length ictors.val.length (by rw [hwd5]; simp)
      have hmc : ((pool'.words.val.drop pool2.words.val.length).take ictors.val.length) = ictors.val := by
        rw [hwd5]; simp
      rw [hmc, hext.1, hb4, hb3, ← hcs, ← hncs] at hc
      have ha := PoolIn.words hr hin (pool2.words.val.length + ictors.val.length) iall.val.length
        (by rw [hwd5]; simp; omega)
      have hma : ((pool'.words.val.drop (pool2.words.val.length + ictors.val.length)).take iall.val.length) =
          iall.val := by
        rw [hwd5]; simp
      rw [hma, hext.1, hb4, ← Nat.add_assoc, show pool3.words_base.val + pool2.words.val.length + ictors.val.length
        = pool3.words_base.val + (pool2.words.val ++ ictors.val).length by simp; omega, ← hwd3, ← hall,
        ← hnall] at ha
      have fbLe : ∀ (b : Bool), (UScalar.cast_fromBool .U32 b).val ≤ 1 := fun b => by cases b <;> decide
      refine ⟨_, decodeIdentity_former rfl (e4 ▸ fbLe irec) (e5 ▸ fbLe iuns) (e6 ▸ fbLe iimp)
        (e7 ▸ fbLe iisk) (e8 ▸ fbLe iproj) (e9 ▸ fbLe ieta) (e10 ▸ fbLe ilarge) hc ha, ?_⟩
      rw [e4, e5, e6, e7, e8, e9, e10]
      simp only [identityK, usize?_narrow hi1, usize?_narrow hi2, usize?_narrow hi3, u32Vec?_val,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, fromBool_val]
      have fbNe : ∀ (b : Bool), decide ((if b = true then 1 else 0) ≠ 0) = b := fun b => by cases b <;> decide
      simp only [fbNe]
    | Constructor cinduct cparams cfields cuns =>
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨payload1, hp1, h⟩ := bind_eq_ok h
      obtain ⟨payload2, n, flags, hrec, hfl, hext, hwd, hp2, hn2⟩ := finish_decl_record h
      have hp1' := extend_val32 hp1
      rw [← Result.ok_injective hs1] at hp1'
      have e3 : i3 = UScalar.cast_fromBool .U32 cuns := (Result.ok_injective hi3).symm
      refine ⟨[], [4#u32, cinduct, i1, i2, i3], payload2, n, flags, hrec, hfl, hext, by rw [hwd, hp1']; simp,
        by rw [hp2]; simp, by rw [hn2, hp1']; rfl, fun _ _ _ _ _ _ => ⟨_, decodeIdentity_ctor rfl, ?_⟩⟩
      rw [e3]
      simp only [identityK, u32?_val, usize?_narrow hi1, usize?_narrow hi2, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, Option.map_some, fromBool_val]
      cases cuns <;> rfl

theorem decl_record_reads {nm : U32} {d : Kernel.env.Decl} {pool pool' : Kernel.snapshot.encode.Pools}
    {rec : Std.Array U32 8#usize}
    (h : Kernel.snapshot.encode.encode_decl_record nm d pool = Result.ok (rec, pool')) :
    PoolExt pool pool' ∧ ∀ b dir Wd Bd i, PoolReads b dir Wd Bd → PoolIn Wd Bd pool' →
      record b dir DECLS 8 i = some (wordsN rec.val) →
      ∃ row, decodeDecl b dir i = some (nm.val, row) ∧ declK row = some { d with «name» := nm } := by
  unfold Kernel.snapshot.encode.encode_decl_record at h
  obtain ⟨⟨⟨ps, nps⟩, pool1⟩, hw1, h⟩ := bind_eq_ok h
  obtain ⟨hps, hnps, hb1, hbb1, hby1, hwd1, -⟩ := pools_words hw1
  obtain ⟨⟨d1, pool2, kind, payload⟩, hk, h⟩ := bind_eq_ok h
  have hK : d1 = d ∧ PoolExt pool1 pool2 ∧ payload.val.length = identityPrefix kind.val ∧
      ∀ b dir Wd Bd, PoolReads b dir Wd Bd → PoolIn Wd Bd pool2 → ∀ q,
        ∃ kv, decodeKind b dir kind.val (wordsN payload.val ++ q) = some kv ∧ kindK kv = some d.kind := by
    clear h
    rcases d with ⟨dn, dp, dty, dk, du, dpar, did⟩
    cases dk with
    | Axiom =>
      have hh := Result.ok_injective hk
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
      exact ⟨rfl, PoolExt.refl _, rfl, fun _ _ _ _ _ _ _ => ⟨_, rfl, rfl⟩⟩
    | Opaque =>
      have hh := Result.ok_injective hk
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
      exact ⟨rfl, PoolExt.refl _, rfl, fun _ _ _ _ _ _ _ => ⟨_, rfl, rfl⟩⟩
    | Definition value hints =>
      obtain ⟨⟨tag, height⟩, ht, hk⟩ := bind_eq_ok hk
      obtain ⟨y, hy, hk⟩ := bind_eq_ok hk
      have hh := Result.ok_injective hk
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl, hpay⟩ := hh
      have hpv : payload.val = [value, tag, height] := by
        rw [← hpay, ← Result.ok_injective hy]; rfl
      refine ⟨rfl, PoolExt.refl _, by rw [hpv]; rfl, fun _ _ _ _ _ _ q => ?_⟩
      cases hints <;>
        · have hh := Result.ok_injective ht
          simp only [Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh
          exact ⟨_, by simp only [hpv, wordsN, List.map_cons, List.map_nil, List.cons_append, decodeKind, idx]; rfl,
            by simp [kindK, hintsK, u32?_val]⟩
    | Constructor induct params fields =>
      obtain ⟨i, hi, hk⟩ := bind_eq_ok hk
      obtain ⟨i1, hi1, hk⟩ := bind_eq_ok hk
      obtain ⟨y, hy, hk⟩ := bind_eq_ok hk
      have hh := Result.ok_injective hk
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl, hpay⟩ := hh
      have hpv : payload.val = [induct, i, i1] := by
        rw [← hpay, ← Result.ok_injective hy]; rfl
      refine ⟨rfl, PoolExt.refl _, by rw [hpv]; rfl, fun _ _ _ _ _ _ q => ?_⟩
      exact ⟨_, by simp only [hpv, wordsN, List.map_cons, List.map_nil, List.cons_append, decodeKind, idx]; rfl,
        by simp [kindK, u32?_val, usize?_narrow hi, usize?_narrow hi1]⟩
    | Quot str =>
      obtain ⟨s2, hs2, hk⟩ := bind_eq_ok hk
      obtain ⟨⟨a, pool3⟩, ha, hk⟩ := bind_eq_ok hk
      obtain ⟨s3, hs3, hk⟩ := bind_eq_ok hk
      obtain ⟨v, hv, hk⟩ := bind_eq_ok hk
      have hh := Result.ok_injective hk
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl, hpay⟩ := hh
      obtain ⟨lo, hi, n, hav, hoff, hn, hwb, hbb, hwds, hbys⟩ := pools_bytes ha
      have hpv : payload.val = [lo, hi, n] := by
        rw [← hpay, to_vec_val hv, ← Result.ok_injective hs3, ← hav]
        simp [Std.Array.to_slice, Slice.from_val]
      refine ⟨rfl, ⟨hwb, hbb, by rw [hwds], by rw [hbys]; exact List.prefix_append _ _⟩, by rw [hpv]; rfl,
        fun b dir Wd Bd hr hin q => ?_⟩
      have hrd := PoolIn.bytes hr hin lo.val hi.val pool1.bytes.val.length n.val (by rw [hbb, hoff])
        (by rw [hbys, hn]; simp)
      have hmid : ((pool1.bytes.val ++ s2.val).drop pool1.bytes.val.length).take n.val = s2.val := by
        rw [hn]; simp
      rw [hbys, hmid] at hrd
      refine ⟨.quotient str, ?_, rfl⟩
      have hp : wordsN payload.val ++ q = lo.val :: hi.val :: n.val :: q := by
        rw [hpv]; rfl
      rw [hp]
      exact decodeKind_quot rfl hrd (utf8_strOfString hs2)
    | Inductive params indices ctors recursive nested all result index
        is_impredicative is_k has_projections has_eta has_large_elim =>
      obtain ⟨⟨⟨cs, ncs⟩, pool3⟩, hw3, hk⟩ := bind_eq_ok hk
      obtain ⟨⟨⟨all1, nall⟩, pool4⟩, hw4, hk⟩ := bind_eq_ok hk
      obtain ⟨i, hi, hk⟩ := bind_eq_ok hk
      obtain ⟨i1, hi1, hk⟩ := bind_eq_ok hk
      obtain ⟨i2, hi2, hk⟩ := bind_eq_ok hk
      obtain ⟨i3, hi3, hk⟩ := bind_eq_ok hk
      obtain ⟨i4, hi4, hk⟩ := bind_eq_ok hk
      obtain ⟨i5, hi5, hk⟩ := bind_eq_ok hk
      obtain ⟨i6, hi6, hk⟩ := bind_eq_ok hk
      obtain ⟨i7, hi7, hk⟩ := bind_eq_ok hk
      obtain ⟨i8, hi8, hk⟩ := bind_eq_ok hk
      obtain ⟨y, hy, hk⟩ := bind_eq_ok hk
      have hh := Result.ok_injective hk
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl, hpay⟩ := hh
      obtain ⟨hcs, hncs, hb3, hbb3, hby3, hwd3, -⟩ := pools_words hw3
      obtain ⟨hall, hnall, hb4, hbb4, hby4, hwd4, -⟩ := pools_words hw4
      have e2 : i2 = UScalar.cast_fromBool .U32 recursive := (Result.ok_injective hi2).symm
      have e4 : i4 = UScalar.cast_fromBool .U32 is_impredicative := (Result.ok_injective hi4).symm
      have e5 : i5 = UScalar.cast_fromBool .U32 is_k := (Result.ok_injective hi5).symm
      have e6 : i6 = UScalar.cast_fromBool .U32 has_projections := (Result.ok_injective hi6).symm
      have e7 : i7 = UScalar.cast_fromBool .U32 has_eta := (Result.ok_injective hi7).symm
      have e8 : i8 = UScalar.cast_fromBool .U32 has_large_elim := (Result.ok_injective hi8).symm
      have hpv : payload.val = [i, i1, i2, cs, ncs, all1, nall, i3, result, index, i4, i5, i6, i7, i8] := by
        rw [← hpay, ← Result.ok_injective hy]; rfl
      have hd3 : (alloc.vec.Vec.deref ctors).val = ctors.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
      have hd4 : (alloc.vec.Vec.deref all).val = all.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hd3] at hwd3 hncs
      rw [hd4] at hwd4 hnall
      refine ⟨rfl, ⟨hb4.trans hb3, hbb4.trans hbb3, by rw [hwd4, hwd3, List.append_assoc]; exact List.prefix_append _ _,
        by rw [hby4, hby3]⟩, by rw [hpv]; rfl, fun b dir Wd Bd hr hin q => ?_⟩
      have hrc := PoolIn.words hr hin pool1.words.val.length ctors.val.length (by rw [hwd4, hwd3]; simp)
      rw [hb4, hb3, hwd4, hwd3, mid_slice] at hrc
      have hra := PoolIn.words hr hin (pool1.words.val.length + ctors.val.length) all.val.length
        (by rw [hwd4, hwd3]; simp only [List.length_append]; omega)
      have hmid2 : ((pool1.words.val ++ ctors.val ++ all.val).drop (pool1.words.val.length + ctors.val.length)).take
          all.val.length = all.val := by simp
      rw [hb4, hb3, hwd4, hwd3, hmid2, ← Nat.add_assoc] at hra
      rw [hwd3] at hall
      have fbLe : ∀ (b : Bool), (UScalar.cast_fromBool .U32 b).val ≤ 1 := fun b => by cases b <;> decide
      refine ⟨.former i.val i1.val (wordsN ctors.val) (decide (i2.val ≠ 0)) i3.val
        (wordsN all.val) result.val index.val
        (decide (i4.val ≠ 0)) (decide (i5.val ≠ 0)) (decide (i6.val ≠ 0))
        (decide (i7.val ≠ 0)) (decide (i8.val ≠ 0)), ?_, ?_⟩
      · rw [← hcs, ← hncs] at hrc
        rw [hb3, List.length_append, ← Nat.add_assoc] at hall
        rw [← hall, ← hnall] at hra
        have hp : wordsN payload.val ++ q = i.val :: i1.val :: i2.val :: cs.val :: ncs.val :: all1.val ::
            nall.val :: i3.val :: result.val :: index.val :: i4.val :: i5.val :: i6.val :: i7.val :: i8.val :: q := by
          rw [hpv]; rfl
        rw [hp]
        exact decodeKind_former rfl (e2 ▸ fbLe recursive) (e4 ▸ fbLe is_impredicative)
          (e5 ▸ fbLe is_k) (e6 ▸ fbLe has_projections) (e7 ▸ fbLe has_eta) (e8 ▸ fbLe has_large_elim) hrc hra
      · rw [e2, e4, e5, e6, e7, e8]
        simp only [kindK, usize?_narrow hi, usize?_narrow hi1, usize?_narrow hi3, u32Vec?_val, u32?_val,
          Option.bind_eq_bind, Option.bind_some, fromBool_val]
        have fbNe : ∀ (b : Bool), decide ((if b = true then 1 else 0) ≠ 0) = b := fun b => by cases b <;> decide
        simp only [fbNe]
        rfl
    | Recursor params indices motives minors rules k induct =>
      obtain ⟨offset, hoff, hk⟩ := bind_eq_ok hk
      obtain ⟨iter, hit, hk⟩ := bind_eq_ok hk
      obtain ⟨⟨d2, pool3⟩, hl, hk⟩ := bind_eq_ok hk
      obtain ⟨wp, hwp, hk⟩ := bind_eq_ok hk
      obtain ⟨i, hi, hk⟩ := bind_eq_ok hk
      obtain ⟨i1, hi1, hk⟩ := bind_eq_ok hk
      obtain ⟨i2, hi2, hk⟩ := bind_eq_ok hk
      obtain ⟨i3, hi3, hk⟩ := bind_eq_ok hk
      obtain ⟨i4, hi4, hk⟩ := bind_eq_ok hk
      obtain ⟨i6, hi6, hk⟩ := bind_eq_ok hk
      obtain ⟨y, hy, hk⟩ := bind_eq_ok hk
      have hh := Result.ok_injective hk
      simp only [Prod.mk.injEq] at hh
      obtain ⟨hd2, rfl, rfl, hpay⟩ := hh
      have hiter : iter = ⟨rules.slice, 0⟩ := by
        simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
          core.slice.Slice.iter] at hit
        exact (Result.ok_injective hit).symm
      subst hiter
      obtain ⟨hdd, hwb, hbb, hby, hpre, hwds, hnf⟩ := decl_record_loop _ _ _ _ hl
      subst hd2
      subst hdd
      have hrv : rules.slice.val.drop 0 = rules.val := rfl
      rw [hrv] at hwds hnf
      have hoffv := words_pos_val hoff
      have hwpv := words_pos_val hwp
      have hwp32 : wp.val < 2 ^ 32 := wp.bv.isLt
      have hlen3 : pool3.words.val.length = pool1.words.val.length + 3 * rules.val.length := by
        have := congrArg List.length hwds
        simp only [wordsN, List.length_map, List.length_append, ruleWords_length] at this
        exact this
      have hi6v : i6.val = rules.val.length := by rw [narrow_val hi6]; simp
      have e4 : i4 = UScalar.cast_fromBool .U32 k := (Result.ok_injective hi4).symm
      have hpv : payload.val = [i, i1, i2, i3, i4, induct, offset, i6] := by
        rw [← hpay, ← Result.ok_injective hy]; rfl
      refine ⟨rfl, ⟨hwb, hbb, hpre, by rw [hby]⟩, by rw [hpv]; rfl, fun b dir Wd Bd hr hin q => ?_⟩
      have hrw := PoolIn.words hr hin pool1.words.val.length (3 * rules.val.length) (by omega)
      have hmid : wordsN ((pool3.words.val.drop pool1.words.val.length).take (3 * rules.val.length)) =
          ruleWords rules.val := by
        rw [wordsN, List.map_take, List.map_drop, ← wordsN, hwds,
          show pool1.words.val.length = (wordsN pool1.words.val).length by simp [wordsN],
          List.drop_left, ← ruleWords_length, List.take_length]
      rw [hmid, hwb, ← hoffv, show 3 * rules.val.length = i6.val * 3 by rw [hi6v]; omega] at hrw
      have hp : wordsN payload.val ++ q = i.val :: i1.val :: i2.val :: i3.val :: i4.val :: induct.val ::
          offset.val :: i6.val :: q := by
        rw [hpv]; rfl
      rw [hp]
      refine ⟨_, decodeKind_rec rfl (by rw [hi6v]; omega) hrw (by rw [hi6v]; exact rules_read rules.val), ?_⟩
      rw [e4]
      simp only [kindK, Option.bind_eq_bind, rules_kernel, usize?_narrow hi, usize?_narrow hi1,
        usize?_narrow hi2, usize?_narrow hi3, u32?_val, vec?_val, Option.bind_some, fromBool_val]
      cases k <;> rfl
  obtain ⟨hd1, hext12, hpl, hdecK⟩ := hK
  subst d1
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoe : o = d.identity := by
    unfold core.option.Option.as_deref at ho
    cases hid : d.identity with
    | none => rw [hid] at ho; exact (Result.ok_injective ho).symm
    | some x =>
      rw [hid] at ho
      simp only [Std.bind_ok] at ho
      exact (Result.ok_injective ho).symm
  subst hoe
  have hdv : ∀ v : alloc.vec.Vec U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by
    simp [alloc.vec.Vec.deref, Slice.from_val]
  change encodeDeclIdentity nm d ps nps kind payload pool2 d.identity = .ok (rec, pool') at h
  have hI := decl_record_identity h
  obtain ⟨mid, idw, payload2, n, flags, hrec, hfl, hext2, hwd', hp2, hn, hdecI⟩ := hI
  rw [hdv] at hwd1 hnps
  have hext01 : PoolExt pool pool1 := ⟨hb1, hbb1, by rw [hwd1]; exact List.prefix_append _ _, by simp [hby1]⟩
  refine ⟨hext01.trans (hext12.trans hext2), fun b dir Wd Bd i hr hin hrd => ?_⟩
  have hin2 : PoolIn Wd Bd pool2 := hin.of_ext hext2
  have hin1 : PoolIn Wd Bd pool1 := hin2.of_ext hext12
  have hpw := PoolIn.words hr hin (pool2.words.val ++ mid).length (payload.val ++ idw).length
    (by rw [hwd']; simp; omega)
  have hmp : (pool'.words.val.drop (pool2.words.val ++ mid).length).take (payload.val ++ idw).length =
      payload.val ++ idw := by
    rw [hwd']; simp
  have hwa : wordsN (payload.val ++ idw) = wordsN payload.val ++ wordsN idw := by simp [wordsN]
  rw [hmp, hext2.1, ← hp2, ← hn, hwa] at hpw
  have hpp := PoolIn.words hr hin1 pool.words.val.length d.params.val.length (by rw [hwd1]; simp)
  have hmq : (pool1.words.val.drop pool.words.val.length).take d.params.val.length = d.params.val := by
    rw [hwd1]; simp
  rw [hmq, hb1, ← hps, ← hnps] at hpp
  obtain ⟨kv, hkv, hkk⟩ := hdecK b dir Wd Bd hr hin2 (wordsN idw)
  obtain ⟨iv, hiv, hik⟩ := hdecI b dir Wd Bd hr hin
  rw [hrec] at hrd
  have hlp : (wordsN payload.val).length = identityPrefix kind.val := by simp [wordsN, hpl]
  have hdrop : (wordsN payload.val ++ wordsN idw).drop (identityPrefix kind.val) = wordsN idw := by
    rw [← hlp, List.drop_left]
  refine ⟨_, decodeDecl_of hrd hpw hkv (by change identityPrefix kind.val ≤ (wordsN payload.val ++ wordsN idw).length; rw [List.length_append, hlp]; omega) (by rw [hdrop]; exact hiv)
    (by change flags.val / 4 = 0; rw [hfl]; exact (flag_bits_dec _ _).2.2) hpp, declK_of rfl hkk hfl hik⟩

end Leap.Image
