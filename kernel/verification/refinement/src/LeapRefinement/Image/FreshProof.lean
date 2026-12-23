module

public import LeapRefinement.Image.FreshSpine
public import LeapRefinement.Image.VisitAgree
public import LeapRefinement.Image.VisitWrite

/-!
# The fresh branch of the encoder writes a stream whose catalogue is its input's

`fresh_writer` proves `FreshWriter`: the stream the fresh branch of `encode` writes loads, and its
mapped declaration lookup is the input's at every key.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint Leap.EndStatement


/-- The index slot of key `k` after the visit: its record number when an entry has key `k`. -/
theorem idxAfter_get {α : Type} : ∀ (es : List (U32 × α)) (l : List Nat) (w : Nat),
    (es.map (·.1.val)).Nodup → (∀ e ∈ es, e.1.val < l.length) → ∀ k,
      (idxAfter l w es)[k]? = match es.findIdx? (fun e => decide (e.1.val = k)) with
        | some j => some (w + j + 1)
        | none => l[k]?
  | [], l, w, _, _, k => by simp [idxAfter]
  | e :: es, l, w, hnd, hlt, k => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := idxAfter_get es (l.set e.1.val (w + 1)) (w + 1) hnd.2
      (fun e' he' => by simp only [List.length_set]; exact hlt e' (by simp [he'])) k
    simp only [idxAfter]
    rw [ih, List.findIdx?_cons]
    by_cases hk : e.1.val = k
    · have hnone : es.findIdx? (fun e => decide (e.1.val = k)) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x hx
        rw [decide_eq_false_iff_not]
        intro hxk
        exact hnd.1 (hk ▸ hxk ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [hnone]
      simp only [hk, decide_true, ↓reduceIte]
      rw [← hk, List.getElem?_set_self (hlt e (by simp))]
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hf : es.findIdx? (fun e => decide (e.1.val = k)) with
      | none => simp [List.getElem?_set_ne hk]
      | some j => simp; omega

theorem idxAfter_length {α : Type} : ∀ (es : List (U32 × α)) (l : List Nat) (w : Nat),
    (idxAfter l w es).length = l.length
  | [], _, _ => rfl
  | e :: es, l, w => by simp only [idxAfter]; rw [idxAfter_length]; simp

/-- `Pages::get` of a record of a sequence all of whose records decode. -/
theorem pageGet_of_all {α : Type} {pageLen : Nat} {decode : Nat → Option α} {len i : Nat} (hi : i < len)
    (hall : ∀ j, j < len → (decode j).isSome) : pageGet pageLen decode len i = decode i := by
  unfold pageGet
  rw [ite_eq_left hi]
  have : (List.range (min len (i / pageLen * pageLen + pageLen) - i / pageLen * pageLen)).all
      (fun k => (decode (i / pageLen * pageLen + k)).isSome) = true := by
    rw [List.all_eq_true]
    intro k hk
    simp only [List.mem_range] at hk
    exact hall _ (by omega)
  simp only [this, ↓reduceIte]

theorem flatten_record {α : Type} : ∀ (recs : List (List α)), (∀ r ∈ recs, r.length = 8) →
    ∀ i (hi : i < recs.length), (recs.flatten.drop (8 * i)).take 8 = recs[i]
  | [], _, i, hi => absurd hi (by simp)
  | r :: rs, h, 0, _ => by
    have hr := h r (by simp)
    simp [← hr]
  | r :: rs, h, i + 1, hi => by
    have hr := h r (by simp)
    have := flatten_record rs (fun x hx => h x (by simp [hx])) i (by simpa using hi)
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [show 8 * (i + 1) = r.length + 8 * i by omega, ← List.drop_drop, List.drop_left]
    exact this

theorem flatten_length8 {α : Type} : ∀ (recs : List (List α)), (∀ r ∈ recs, r.length = 8) →
    recs.flatten.length = 8 * recs.length
  | [], _ => rfl
  | r :: rs, h => by
    have hr := h r (by simp)
    have := flatten_length8 rs (fun x hx => h x (by simp [hx]))
    simp [hr, this]; omega

section spine
variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem secView_nil (j : Nat) : secView List.nil List.nil j = List.nil := by
  simp [secView]

/-- Views a frame keeps: outside `S`, the view after is the view before. -/
theorem frame_step {S : Nat → Prop} {x x' : Kernel.flat.writer.Writer W} (hf : SecFrame abs S x x')
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs x done cur) :
    ∃ done' cur', WriterAt abs x' done' cur' ∧ ∀ j, ¬ S j → secView done' cur' j = secView done cur j := by
  obtain ⟨d, c, h1, -, h2⟩ := hf done cur hx
  exact ⟨d, c, h1, h2⟩

/-- Collecting the byte pool adds one three-word range per byte-array literal. -/
theorem byte_ranges_spec {input : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (pool : Kernel.snapshot.encode.Pools)
      (ranges : alloc.vec.Vec (Array U32 3#usize)) pool' ranges',
      Kernel.snapshot.encode.encode_loop0 iter input pool ranges = .ok (pool', ranges') →
      PoolExt pool pool' ∧ ranges'.val.length = ranges.val.length + (iter.end.val - iter.start.val) := by
  partial_induct Kernel.snapshot.encode.encode_loop0
  intro f ih iter pool ranges pool' ranges' h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_usize_spec hn
  cases o with
  | none =>
    cases Result.ok_injective h
    refine ⟨PoolExt.refl _, ?_⟩
    have : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    omega
  | some i =>
    have hpos : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hpos
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨rec, pool1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨ranges1, hp, h⟩ := bind_eq_ok h
    obtain ⟨hext, hlen⟩ := ih _ _ _ _ _ h
    refine ⟨(bytes_ext hb).trans hext, ?_⟩
    rw [hlen, Leap.Refinement.Models.vec_push_val hp, List.length_append,
      List.length_singleton, hst, hen]
    omega

/-- Range writes preserve the earlier sections and append twelve bytes per record to section 21. -/
theorem byte_section_writes (hs : SinkFollows wi si abs) {input : Kernel.parse.Input} :
    ∀ (iter : alloc.vec.into_iter.IntoIter (Array U32 3#usize)) (out : Kernel.flat.writer.Writer W)
      (done : List (List U8)) (cur : List U8) s, WriterAt abs out done cur →
      Kernel.snapshot.encode.encode_loop1 wi si iter input out = .ok s →
      match s with
      | .inl (inp, out') => inp = input ∧ ∃ done' cur', WriterAt abs out' done' cur' ∧
          (∀ j, j ≠ 20 → secView done' cur' j = secView done cur j) ∧
          secView done' cur' 20 = secView done cur 20 ++ leBytes32 (iter.val.map (·.val)).flatten
      | .inr (.Err _) => True
      | .inr (.Ok _) => False := by
  partial_induct Kernel.snapshot.encode.encode_loop1
  intro f ih iter out done cur s hx h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  have hn' := into_iter_next hn
  cases o with
  | none =>
    cases Result.ok_injective h
    split at hn'
    · rename_i hv
      exact ⟨rfl, done, cur, hx, fun _ _ => rfl, by simp [hv, leBytes32]⟩
    · cases hn'.1
  | some byteRange =>
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    cases Result.ok_injective hsl
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    cases r with
    | Err e => cases Result.ok_injective h; trivial
    | Ok u =>
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      have step := ih _ _ _ _ _ hx1 h
      rcases s with ⟨inp, out'⟩ | r'
      · obtain ⟨he, d2, c2, hx2, ho2, hw2⟩ := step
        split at hn'
        · cases hn'
        rename_i x tl hv
        obtain ⟨heq, htl⟩ := hn'
        cases heq
        simp only [sec_BYTE_ARRAYS_val, Nat.reduceSub] at hv1
        refine ⟨he, d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1, ite_eq_right hj], ?_⟩
        rw [hw2, hv1, ite_eq_left rfl, htl, hv]
        simp [Array.to_slice, Slice.from_val, leBytes32_append, List.append_assoc]
      · cases r' <;> exact step

private theorem byte_section_finish (hs : SinkFollows wi si abs)
    {input : Kernel.parse.Input} {source : U64 × U64} {w : W}
    {iter : alloc.vec.into_iter.IntoIter (Array U32 3#usize)}
    {out : Kernel.flat.writer.Writer W} {done : List (List U8)} {cur : List U8} {s}
    (hx : WriterAt abs out done cur)
    (ht : Kernel.snapshot.encode.encode_loop1 wi si iter input out = .ok s)
    (hf : (match s with
      | .inl p => let (inp, dst) := p; Kernel.flat.writer.Writer.finish wi si dst inp.count source
      | .inr r => .ok r) = .ok (.Ok w)) :
    ∃ dst done' cur', WriterAt abs dst done' cur' ∧
      (∀ j, j ≠ 20 → secView done' cur' j = secView done cur j) ∧
      Kernel.flat.writer.Writer.finish wi si dst input.count source = .ok (.Ok w) := by
  have hw := byte_section_writes hs _ _ _ _ _ hx ht
  rcases s with ⟨inp, dst⟩ | r
  · obtain ⟨rfl, d, c, hd, he, -⟩ := hw
    exact ⟨dst, d, c, hd, he, hf⟩
  · cases r with
    | Err _ => cases Result.ok_injective hf
    | Ok _ => exact False.elim hw

theorem byte_range_bytes_length (ranges : List (Array U32 3#usize)) :
    (leBytes32 (ranges.map (·.val)).flatten).length = 12 * ranges.length := by
  induction ranges with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.flatten_cons, leBytes32_append, List.length_append, leBytes32_length, ih]
    have hr : r.val.length = 3 := by simp
    rw [hr, List.length_cons]
    omega

private theorem visited_decls_agree {input : Kernel.parse.Input} (hok : WriterInputOK input)
    {v : alloc.vec.Vec (U32 × Kernel.storage.producer.SortedSource)}
    (hv : Kernel.storage.producer.Map.sorted_sources_uncached Kernel.U32.Insts.CoreHashHash
      core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32
      core.clone.CloneU32 DeclInst input.env.decls = .ok v)
    {es : List (U32 × Kernel.env.Decl)}
    (hS : List.Forall₂ (fun e p => e.1 = p.1 ∧ SourceRead input.env.decls p.1 p.2 e.2) es v.val) :
    (es.map fun e => e.1.val).Pairwise (· < ·) ∧
      ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = .ok (some d)) ∧
        ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = .ok none) := by
  obtain ⟨hasc, hres, habs⟩ := sorted_sources_agrees input.env.decls v hok.flat hv
  have hkeq : es.map (·.1) = v.val.map (·.1) := by
    suffices ∀ (l1 : List (U32 × Kernel.env.Decl)) (l2 : List (U32 × Kernel.storage.producer.SortedSource)),
        List.Forall₂ (fun e p => e.1 = p.1 ∧ SourceRead input.env.decls p.1 p.2 e.2) l1 l2 →
          l1.map (·.1) = l2.map (·.1) from this _ _ hS
    intro l1 l2 hl
    induction hl with
    | nil => rfl
    | cons he _ ih => simp [he.1, ih]
  have hasc' : (es.map fun e => e.1.val).Pairwise (· < ·) := by
    have : es.map (fun e => e.1.val) = v.val.map (fun e => e.1.val) := by
      rw [show (fun e : U32 × Kernel.env.Decl => e.1.val) = (fun k : U32 => k.val) ∘ Prod.fst from rfl,
        ← List.map_map, hkeq, List.map_map]
      rfl
    rw [this]; exact hasc
  have hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) := by
    intro k
    refine ⟨fun d hd => ?_, fun hn => habs k (fun s hs => ?_)⟩
    · obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hd
      have hF2 := (List.forall₂_iff_get.mp hS)
      have hjv : j < v.val.length := hF2.1 ▸ hj
      obtain ⟨hk1, er, a, her, ha, had⟩ := hF2.2 j hj hjv
      obtain ⟨er', d', her', ha', hl⟩ := hres v.val[j] (List.getElem_mem hjv)
      simp only [List.get_eq_getElem] at hk1 her ha had
      rw [hjd] at hk1 had
      simp only at hk1 had
      rw [her] at her'
      cases Result.ok_injective her'
      rw [ha] at ha'
      cases Result.ok_injective ha'
      rw [hk1]
      rw [← had]
      exact hl
    · obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hs
      have hF2 := (List.forall₂_iff_get.mp hS)
      have hje : j < es.length := hF2.1.symm ▸ hj
      have hk1 := (hF2.2 j hje hj).1
      simp only [List.get_eq_getElem] at hk1
      rw [hjd] at hk1
      simp only at hk1
      exact hn es[j].2 (by rw [← hk1]; exact List.getElem_mem hje)
  exact ⟨hasc', hlook⟩

private theorem fresh_stream_catalogue {input : Kernel.parse.Input} (hok : WriterInputOK input)
    {fp : U64} {source : U64 × U64} {secs : List (List U8)}
    (h21 : secs.length = 21)
    (hmax : (streamOf fp source (u64of input.count.val) secs).length ≤ Usize.max)
    (hcv : (u64of input.count.val).val = input.count.val)
    {es : List (U32 × Kernel.env.Decl)} {recs : List (List U32)}
    {pool4 : Kernel.snapshot.encode.Pools} {idx : alloc.vec.Vec U32} {tn : Nat}
    (hsD : secs.getD (DECLS - 1) List.nil = leBytes32 recs.flatten)
    (hsW : secs.getD (WORDS - 1) List.nil = leBytes32 pool4.words.val)
    (hsB : secs.getD (BYTES - 1) List.nil = pool4.bytes.val)
    (hsI : secs.getD (DECL_INDEX - 1) List.nil = leBytes32 idx.val)
    (hF : List.Forall₂ (fun rec e => rec.length = 8 ∧ RecReads pool4 e.1 e.2 rec) recs es)
    (hb0 : pool4.words_base.val = 0 ∧ pool4.bytes_base.val = 0)
    (hidxA : wordsN idx.val = idxAfter (wordsN (List.replicate tn 0#u32)) 0 es)
    (hasc' : (es.map fun e => e.1.val).Pairwise (· < ·))
    (hkeys' : ∀ e ∈ es, e.1.val < tn)
    (hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = .ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = .ok none)) :
    CatalogueEqAt input (.mapped (bytesOfL (streamOf fp source (u64of input.count.val) secs))
      (streamDir input.count.val secs) List.nil) := by
  have hdd : streamDir (u64of input.count.val).val secs = streamDir input.count.val secs := by
    rw [hcv]
  have hrl : recs.length = es.length := hF.length_eq
  have hall : ∀ i (hi : i < recs.length), (recs[i]).length = 8 ∧ RecReads pool4 es[i].1 es[i].2 recs[i] := by
    intro i hi
    exact (List.forall₂_iff_get.mp hF).2 i hi (by omega)
  have hl8 : ∀ r ∈ recs, r.length = 8 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hall i hi).1
  have hflen := flatten_length8 recs hl8
  have hreads : PoolReads (bytesOfL (streamOf fp source (u64of input.count.val) secs)) (streamDir input.count.val secs) (wordsN pool4.words.val) (bytesN pool4.bytes.val) := by
    rw [← hdd]; exact stream_poolReads h21 hmax hsW hsB
  have hin : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool4 :=
    ⟨by rw [hb0.1]; simp, by rw [hb0.2]; simp, by rw [hb0.1]; exact Nat.zero_le _, by rw [hb0.2]; exact Nat.zero_le _⟩
  -- the declaration records
  have hdivD : (leBytes32 recs.flatten).length % widths.getD (DECLS - 1) 0 = 0 := by
    rw [leBytes32_length, hflen]; simp [DECLS, widths]; omega
  have hrec : ∀ i (hi : i < recs.length), record (bytesOfL (streamOf fp source (u64of input.count.val)
      secs)) (streamDir input.count.val secs) DECLS 8 i =
      some (wordsN recs[i]) := by
    intro i hi
    unfold record
    rw [← hdd, u32Slice_sec h21 hmax (by decide) (by decide) hsD hdivD (by rw [hflen]; omega), Nat.mul_comm,
      flatten_record recs hl8 i hi]
  have hdecode : ∀ i (hi : i < es.length), ∃ row, decodeDecl (bytesOfL (streamOf fp source
      (u64of input.count.val) secs)) (streamDir input.count.val secs) i =
      some (es[i].1.val, row) ∧ declK row = some { es[i].2 with «name» := es[i].1 } :=
    fun i hi => (hall i (by omega)).2 _ _ _ _ i hreads hin (hrec i (by omega))
  -- the directory's counts
  have hcD : (streamDir input.count.val secs).countOf DECLS = es.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsD, leBytes32_length, hflen, ← hrl]
    simp [DECLS, widths]; omega
  have hidxlen : idx.val.length = tn := by
    have := congrArg List.length hidxA
    simp only [wordsN, List.length_map, idxAfter_length] at this
    rw [this, List.length_replicate]
  have hdivI : (leBytes32 idx.val).length % widths.getD (DECL_INDEX - 1) 0 = 0 := by
    rw [leBytes32_length]; simp [DECL_INDEX, widths]
  have hcI : (streamDir input.count.val secs).countOf DECL_INDEX = tn := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsI, leBytes32_length, hidxlen]
    simp [DECL_INDEX, widths]
  have hslot : ∀ k (hk : k < tn), u32At (bytesOfL (streamOf fp source (u64of input.count.val) secs)) (streamDir input.count.val secs) DECL_INDEX k = some (idx.val[k]'(by omega)).val :=
    fun k hk => by rw [← hdd]; exact u32At_sec h21 hmax (by decide) (by decide) hsI hdivI (by omega)
  have hnd : (es.map (·.1.val)).Nodup := hasc'.imp Nat.ne_of_lt
  have hslotv : ∀ k (hk : k < tn), (idx.val[k]'(by omega)).val =
      match es.findIdx? (fun e => decide (e.1.val = k)) with
      | some j => 0 + j + 1
      | none => 0 := by
    intro k hk
    have e1 : (wordsN idx.val)[k]? = some (idx.val[k]'(by omega)).val := by
      simp [wordsN, List.getElem?_eq_getElem (show k < idx.val.length by omega)]
    rw [hidxA, idxAfter_get es _ 0 hnd (fun e he => by
      simp only [wordsN, List.length_map, List.length_replicate]; exact hkeys' e he) k] at e1
    cases hf : es.findIdx? (fun e => decide (e.1.val = k)) with
    | some j => rw [hf] at e1; simpa using e1.symm
    | none =>
      rw [hf] at e1
      simp [wordsN, hk] at e1
      change _ = 0
      exact e1
  -- the mapped lookup at every key
  refine ⟨trivial, fun k => ?_⟩
  change observe _ = mappedBase _ _ k
  unfold mappedBase baseDecl
  rw [hcI]
  by_cases hk : k.val < tn
  · rw [ite_eq_left hk, hslot k.val hk, hslotv k.val hk]
    cases hf : es.findIdx? (fun e => decide (e.1.val = k.val)) with
    | none =>
      simp only
      have hn : ∀ d, (k, d) ∉ es := by
        intro d hd
        rw [List.findIdx?_eq_none_iff] at hf
        have := hf _ hd
        simp at this
      exact observe_absent.mpr ((hlook k).2 hn)
    | some j =>
      simp only [Nat.zero_add]
      obtain ⟨hj, hjk, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hkj : es[j].1.val = k.val := by simpa using hjk
      rw [hcD, pageGet_of_all hj (fun i hi => by
        obtain ⟨row, hr, -⟩ := hdecode i hi
        rw [hr]; rfl)]
      obtain ⟨row, hr, hdk⟩ := hdecode j hj
      rw [hr]
      simp only [hkj, ↓reduceIte, hdk]
      have hek : es[j].1 = k := UScalar.eq_of_val_eq hkj
      have hlk := (hlook k).1 es[j].2 (by rw [← hek]; exact List.getElem_mem hj)
      have hname := hok.keyName k es[j].2 hlk
      rw [observe_present.mpr hlk, hek]
      congr 1
      cases hd : es[j].2
      simp only [hd] at hname
      simp [hname]
  · rw [ite_eq_right hk]
    have hn : ∀ d, (k, d) ∉ es := fun d hd => hk (hkeys' _ hd)
    exact observe_absent.mpr ((hlook k).2 hn)
private theorem fresh_write_finish {input : Kernel.parse.Input} {source : U64 × U64} {fp : U64}
    {out : Kernel.flat.writer.Writer W} {w : W} {dF : List (List U8)} {cF : List U8}
    (hs : SinkFollows wi si abs) (hfp : _root_.flat.fingerprint = .ok fp) (hok : WriterInputOK input)
    (hxF : WriterAt abs out dF cF)
    (hfin : Kernel.flat.writer.Writer.finish wi si out input.count source = .ok (.Ok w))
    (hchk : ∀ (c : U64) secs, secs.length = 21 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes))
    {es : List (U32 × Kernel.env.Decl)} {recs : List (List U32)}
    {pool4 : Kernel.snapshot.encode.Pools} {idx : alloc.vec.Vec U32} {tn : Nat}
    (v8 : secView dF cF 8 = leBytes32 recs.flatten)
    (v9 : secView dF cF 9 = leBytes32 pool4.words.val)
    (v10 : secView dF cF 10 = pool4.bytes.val)
    (v16 : secView dF cF 16 = leBytes32 idx.val)
    (hF : List.Forall₂ (fun rec e => rec.length = 8 ∧ RecReads pool4 e.1 e.2 rec) recs es)
    (hb0 : pool4.words_base.val = 0 ∧ pool4.bytes_base.val = 0)
    (hidxA : wordsN idx.val = idxAfter (wordsN (List.replicate tn 0#u32)) 0 es)
    (hasc' : (es.map fun e => e.1.val).Pairwise (· < ·))
    (hkeys' : ∀ e ∈ es, e.1.val < tn)
    (hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = .ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = .ok none)) :
    ∃ d, loadDirectory (formatOf source fp) (bytesOfL (abs w).bytes) = .ok d ∧
      CatalogueEqAt input (.mapped (bytesOfL (abs w).bytes) d List.nil) := by
  -- the stream and its directory
  obtain ⟨hw, h21, -, hm⟩ := writer_finish_ok hs hxF hfp hfin
  have hb : (abs w).bytes = streamOf fp source (u64of input.count.val) (closedSecs dF cF) := by
    rw [hw]; rfl
  have hcv : (u64of input.count.val).val = input.count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le input.count.bv.isLt (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [h])))
  have hchk' := hchk (u64of input.count.val) (closedSecs dF cF) h21 hb
  rw [hcv] at hchk'
  obtain ⟨-, hload⟩ := writer_stream_loads hs hxF hfp hfin hchk'
  refine ⟨_, hload, ?_⟩
  -- the catalogue at every key
  rw [hb]
  have hmax : (streamOf fp source (u64of input.count.val) (closedSecs dF cF)).length ≤ Usize.max := by
    have hiu : Isize.max.toNat ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
    rw [streamOf_length _ _ _ _ h21]; exact hm.trans hiu
  have hsec : ∀ j, j < 21 → (closedSecs dF cF).getD j List.nil = secView dF cF j :=
    fun j hj => closedSecs_getD hxF.le hj
  have hsD : (closedSecs dF cF).getD (DECLS - 1) List.nil = leBytes32 recs.flatten := by
    rw [show DECLS - 1 = 8 from rfl, hsec 8 (by decide), v8]
  have hsW : (closedSecs dF cF).getD (WORDS - 1) List.nil = leBytes32 pool4.words.val := by
    rw [show WORDS - 1 = 9 from rfl, hsec 9 (by decide), v9]
  have hsB : (closedSecs dF cF).getD (BYTES - 1) List.nil = pool4.bytes.val := by
    rw [show BYTES - 1 = 10 from rfl, hsec 10 (by decide), v10]
  have hsI : (closedSecs dF cF).getD (DECL_INDEX - 1) List.nil = leBytes32 idx.val := by
    rw [show DECL_INDEX - 1 = 16 from rfl, hsec 16 (by decide), v16]
  exact fresh_stream_catalogue hok h21 hmax hcv hsD hsW hsB hsI hF hb0 hidxA hasc' hkeys' hlook

private theorem fresh_prefix (hs : SinkFollows wi si abs) {input : Kernel.parse.Input}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 : Kernel.flat.writer.Writer W}
    {pool0 pool1 pool2 pool3 : Kernel.snapshot.encode.Pools}
    {fnames fbounds lh nh dh : alloc.vec.Vec U32} {tn : Usize}
    (hx0 : WriterAt abs x0 List.nil List.nil)
    (h1 : Kernel.snapshot.encode.write_packed_nodes wi si x0 input none = .ok (.Ok (fnames, fbounds), x1))
    (h2 : Kernel.snapshot.encode.write_extra wi si x1 input none = .ok (.Ok (), x2))
    (h3 : Kernel.snapshot.encode.write_level_args wi si x2 input none = .ok (.Ok (), x3))
    (h4 : Kernel.snapshot.encode.write_wide_masks wi si x3 input none = .ok (.Ok (), x4))
    (h5 : Kernel.snapshot.encode.write_nats wi si x4 input none pool0 = .ok (.Ok (), x5, pool1))
    (h6 : Kernel.snapshot.encode.write_strs wi si x5 input none pool1 = .ok (.Ok (), x6, pool2))
    (h7 : Kernel.snapshot.encode.write_levels wi si x6 input none = .ok (.Ok lh, x7))
    (h8 : Kernel.snapshot.encode.write_names wi si x7 input none pool2 tn = .ok (.Ok (nh, dh), x8, pool3)) :
    ∃ d c, WriterAt abs x8 d c ∧ PoolExt pool0 pool3 ∧ ∀ j, 8 ≤ j → secView d c j = [] := by
  obtain ⟨d1, c1, hx1, hv1⟩ := frame_step (write_packed_nodes_frame hs h1) hx0
  obtain ⟨d2, c2, hx2, hv2⟩ := frame_step (write_extra_frame hs h2) hx1
  obtain ⟨d3, c3, hx3, hv3⟩ := frame_step (write_level_args_frame hs h3) hx2
  obtain ⟨d4, c4, hx4, hv4⟩ := frame_step (write_wide_masks_frame hs h4) hx3
  obtain ⟨hf5, hpe5⟩ := write_nats_frame hs h5
  obtain ⟨d5, c5, hx5, hv5⟩ := frame_step hf5 hx4
  obtain ⟨hf6, hpe6⟩ := write_strs_frame hs h6
  obtain ⟨d6, c6, hx6, hv6⟩ := frame_step hf6 hx5
  obtain ⟨d7, c7, hx7, hv7⟩ := frame_step (write_levels_frame hs h7) hx6
  obtain ⟨hf8, hpe8⟩ := write_names_frame hs h8
  obtain ⟨d8, c8, hx8, hv8⟩ := frame_step hf8 hx7
  refine ⟨d8, c8, hx8, (hpe5.trans hpe6).trans hpe8, ?_⟩
  intro j hj
  rw [hv8 j (by simp only [sec_NAMES_val]; omega), hv7 j (by simp only [sec_LEVELS_val]; omega),
      hv6 j (by simp only [sec_STRS_val]; omega), hv5 j (by simp only [sec_NATS_val]; omega),
      hv4 j (by simp only [sec_WIDE_MASKS_val]; omega), hv3 j (by simp only [sec_LEVEL_ARGS_val]; omega),
      hv2 j (by simp only [sec_EXTRA_val]; omega), hv1 j (by simp only [sec_PACKED_NODES_val]; omega),
      secView_nil]

private theorem fresh_suffix (hs : SinkFollows wi si abs)
    {input : Kernel.parse.Input} {source : U64 × U64} {w : W}
    {d8 d9 : List (List U8)} {c8 c9 : List U8} {recs : List (List U32)}
    {x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : Kernel.flat.writer.Writer W}
    {pool5 : Kernel.snapshot.encode.Pools} {idx : alloc.vec.Vec U32} {nc mc tk : U32}
    {levels names display : Slice U64} {freeNames freeBounds : Slice U32} {bootstrap : Slice U8}
    {iter : alloc.vec.into_iter.IntoIter (Array U32 3#usize)} {tail}
    (beforeDecls : ∀ j, 8 ≤ j → secView d8 c8 j = List.nil)
    (hx9 : WriterAt abs x9 d9 c9)
    (hv9 : ∀ j, secView d9 c9 j = if j = Kernel.flat.DECLS.val - 1 then
      secView d8 c8 j ++ leBytes32 recs.flatten else secView d8 c8 j)
    (h10 : Kernel.flat.writer.Writer.u32s wi si x9 Kernel.flat.WORDS pool5.words.deref = .ok (.Ok (), x10))
    (h11 : Kernel.flat.writer.Writer.put wi si x10 Kernel.flat.BYTES pool5.bytes.deref = .ok (.Ok (), x11))
    (h12 : Kernel.snapshot.encode.write_hints_fresh wi si x11 input nc mc tk = .ok (.Ok (), x12))
    (h13 : Kernel.flat.writer.Writer.u64s wi si x12 Kernel.flat.LEVEL_TABLE levels = .ok (.Ok (), x13))
    (h14 : Kernel.flat.writer.Writer.u64s wi si x13 Kernel.flat.NAME_TABLE names = .ok (.Ok (), x14))
    (h15 : Kernel.flat.writer.Writer.u64s wi si x14 Kernel.flat.DISPLAY_TABLE display = .ok (.Ok (), x15))
    (h16 : Kernel.flat.writer.Writer.u32s wi si x15 Kernel.flat.DECL_INDEX idx.deref = .ok (.Ok (), x16))
    (h17 : Kernel.flat.writer.Writer.u32s wi si x16 Kernel.flat.FREE_NAMES freeNames = .ok (.Ok (), x17))
    (h18 : Kernel.flat.writer.Writer.u32s wi si x17 Kernel.flat.FREE_BOUNDS freeBounds = .ok (.Ok (), x18))
    (h19 : Kernel.flat.writer.Writer.put wi si x18 Kernel.flat.BOOTSTRAP bootstrap = .ok (.Ok (), x19))
    (ht : Kernel.snapshot.encode.encode_loop1 wi si iter input x19 = .ok tail)
    (hfin : (match tail with
      | .inl p => let (inp, dst) := p; Kernel.flat.writer.Writer.finish wi si dst inp.count source
      | .inr r => .ok r) = .ok (.Ok w)) :
    ∃ out dF cF, WriterAt abs out dF cF ∧
      Kernel.flat.writer.Writer.finish wi si out input.count source = .ok (.Ok w) ∧
      secView dF cF 8 = leBytes32 recs.flatten ∧
      secView dF cF 9 = leBytes32 pool5.words.val ∧
      secView dF cF 10 = pool5.bytes.val ∧
      secView dF cF 16 = leBytes32 idx.val := by
  obtain ⟨d10, c10, hx10, -, -, hv10⟩ := u32s_view hs hx9 h10
  obtain ⟨d11, c11, hx11, -, -, hv11⟩ := put_view hs hx10 h11
  obtain ⟨d12, c12, hx12, hv12⟩ := frame_step (hints_frame hs h12) hx11
  obtain ⟨d13, c13, hx13, hv13⟩ := frame_step (u64s_frame hs h13) hx12
  obtain ⟨d14, c14, hx14, hv14⟩ := frame_step (u64s_frame hs h14) hx13
  obtain ⟨d15, c15, hx15, hv15⟩ := frame_step (u64s_frame hs h15) hx14
  obtain ⟨d16, c16, hx16, -, -, hv16⟩ := u32s_view hs hx15 h16
  obtain ⟨d17, c17, hx17, hv17⟩ := frame_step (u32s_frame hs h17) hx16
  obtain ⟨d18, c18, hx18, hv18⟩ := frame_step (u32s_frame hs h18) hx17
  obtain ⟨d19, c19, hx19, hv19⟩ := frame_step (put_frame hs h19) hx18
  obtain ⟨out, dF, cF, hxF, hvF, hf⟩ := byte_section_finish (source := source) hs hx19 ht hfin
  have afterIndex (j : Nat) (hj : j ≤ 16) : secView dF cF j = secView d16 c16 j := by
    rw [hvF j (by omega), hv19 j (by simp only [sec_BOOTSTRAP_val]; omega), hv18 j (by simp only [sec_FREE_BOUNDS_val]; omega),
      hv17 j (by simp only [sec_FREE_NAMES_val]; omega)]
  have beforeIndex (j : Nat) (hj : j ≤ 10 ∨ j = 16) : secView d15 c15 j = secView d11 c11 j := by
    rw [hv15 j (by simp only [sec_DISPLAY_TABLE_val]; omega), hv14 j (by simp only [sec_NAME_TABLE_val]; omega),
      hv13 j (by simp only [sec_LEVEL_TABLE_val]; omega), hv12 j (by simp only [sec_HINTS_val, sec_HINT_TABLE_val]; omega)]
  have v8 : secView dF cF 8 = leBytes32 recs.flatten := by
    rw [afterIndex 8 (by decide), hv16 8, beforeIndex 8 (.inl (by decide)), hv11 8, hv10 8, hv9 8,
      beforeDecls 8 (by decide)]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val]
  have v9 : secView dF cF 9 = leBytes32 pool5.words.val := by
    rw [afterIndex 9 (by decide), hv16 9, beforeIndex 9 (.inl (by decide)), hv11 9, hv10 9, hv9 9,
      beforeDecls 9 (by decide)]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  have v10 : secView dF cF 10 = pool5.bytes.val := by
    rw [afterIndex 10 (by decide), hv16 10, beforeIndex 10 (.inl (by decide)), hv11 10, hv10 10, hv9 10,
      beforeDecls 10 (by decide)]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  have v16 : secView dF cF 16 = leBytes32 idx.val := by
    rw [afterIndex 16 (by decide), hv16 16, beforeIndex 16 (.inr rfl), hv11 16, hv10 16, hv9 16,
      beforeDecls 16 (by decide)]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  exact ⟨out, dF, cF, hxF, hf, v8, v9, v10, v16⟩

private theorem stream_bootstrap_modules_empty {W : Type}
    (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W)
    (out : Kernel.flat.writer.Writer W) (input : Kernel.parse.Input)
    {r : core.result.Result Unit core.io.error.Error}
    {out' : Kernel.flat.writer.Writer W}
    (h : Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules wi si out input
        (Slice.from [] (Nat.zero_le _)) = Result.ok (r, out')) :
    r = .Ok () ∧ out' = out := by
  unfold Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules at h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  simp only [Std.bind_ok] at h
  rw [Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0.eq_def] at h
  have hnext : core.slice.iter.IteratorSliceIter.next
      { slice := Slice.from ([] : List (U32 × Array U8 32#usize)) (Nat.zero_le _), i := 0 } =
      Result.ok (none, { slice := Slice.from [] (Nat.zero_le _), i := 0 }) := by
    unfold core.slice.iter.IteratorSliceIter.next; simp
  rw [hnext, Std.bind_ok] at h
  exact Prod.mk.inj (Result.ok_injective h).symm

/-- `FreshWriter` holds, conditional on the sink premise `SinkFollows`, with the input invariants
(`WriterInputOK` and the directory checks) as hypotheses whose producers are separate. -/
theorem fresh_writer : FreshWriter := by
  intro W wi si abs input source w0 w fp hs hfp hok hbase h hchk
  unfold Kernel.snapshot.encode.encode' at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok x0 =>
  have hx0 := writer_new hs hr0
  obtain ⟨bimg, hb, h⟩ := bind_eq_ok h
  rw [hbase] at hb
  cases Result.ok_injective hb
  obtain ⟨pool0, hp0, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, x1⟩, h1, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok fv =>
  obtain ⟨fnames, fbounds⟩ := fv
  obtain ⟨⟨r2, x2⟩, h2, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u2 =>
  obtain ⟨⟨r3, x3⟩, h3, h⟩ := bind_eq_ok h
  cases r3 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u3 =>
  obtain ⟨⟨r4, x4⟩, h4, h⟩ := bind_eq_ok h
  cases r4 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u4 =>
  obtain ⟨⟨r5, x5, pool1⟩, h5, h⟩ := bind_eq_ok h
  cases r5 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u5 =>
  obtain ⟨⟨r6, x6, pool2⟩, h6, h⟩ := bind_eq_ok h
  cases r6 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u6 =>
  obtain ⟨⟨r7, x7⟩, h7, h⟩ := bind_eq_ok h
  cases r7 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok lh =>
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨tn, htn, h⟩ := bind_eq_ok h
  obtain ⟨⟨r8, x8, pool3⟩, h8, h⟩ := bind_eq_ok h
  cases r8 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok hashes =>
  obtain ⟨nh, dh⟩ := hashes
  obtain ⟨⟨r9, x9, pool4⟩, h9, h⟩ := bind_eq_ok h
  cases r9 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok idx =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨pool5, ranges⟩, hRanges, h⟩ := bind_eq_ok h
  have hextBytes := (byte_ranges_spec _ _ _ _ _ hRanges).1
  simp only [Std.bind_ok] at h
  obtain ⟨⟨r10, x10⟩, h10, h⟩ := bind_eq_ok h
  cases r10 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u10 =>
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases Result.ok_injective hs2
  obtain ⟨⟨r11, x11⟩, h11, h⟩ := bind_eq_ok h
  cases r11 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u11 =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨nc, hnc, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
  obtain ⟨⟨r12, x12⟩, h12, hs5⟩ := bind_eq_ok hs5
  cases r12 with
  | Err e =>
    cases Result.ok_injective hs5
    exact absurd (Result.ok_injective h) (by simp)
  | Ok u12 =>
  cases Result.ok_injective hs5
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r13, x13⟩, h13, h⟩ := bind_eq_ok h
  cases r13 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u13 =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r14, x14⟩, h14, h⟩ := bind_eq_ok h
  cases r14 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u14 =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r15, x15⟩, h15, h⟩ := bind_eq_ok h
  cases r15 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u15 =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r16, x16⟩, h16, h⟩ := bind_eq_ok h
  cases r16 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u16 =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r17, x17⟩, h17, h⟩ := bind_eq_ok h
  cases r17 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u17 =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r18, x18⟩, h18, h⟩ := bind_eq_ok h
  cases r18 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u18 =>
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r19, x19⟩, h19, h⟩ := bind_eq_ok h
  cases r19 with
  | Err e => exact absurd (Result.ok_injective h) (by simp)
  | Ok u19 =>
  obtain ⟨⟨r20, x20⟩, h20, hafter⟩ := bind_eq_ok h
  rcases stream_bootstrap_modules_empty wi si x19 input h20 with ⟨rfl, rfl⟩
  obtain ⟨_, hs15, hafter⟩ := bind_eq_ok hafter
  cases Result.ok_injective hs15
  obtain ⟨_, -, hafter⟩ := bind_eq_ok hafter
  obtain ⟨tail, ht, hfin⟩ := bind_eq_ok hafter
  clear * - hs hfp hok hchk hx0 hp0 hextBytes hnc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    h15 h16 h17 h18 h19 ht hfin
  -- the declaration visit
  obtain ⟨v, idx0, hv, hidx0, hloop⟩ := decls_fresh h9
  have hasc := (sorted_sources_agrees input.env.decls v hok.flat hv).1
  have hkeys0 := decls_loop0_keys _ _ _ _ _ _ hloop
  simp only [hidx0, List.length_replicate] at hkeys0
  have htn32 : tn.val < 2 ^ 32 := by rw [← narrow_val hnc]; exact nc.bv.isLt
  have hvlen := ascending_length_le _ tn.val hasc (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hkeys0 e he)
  simp only [List.length_map] at hvlen
  -- the writer's views, section by section
  obtain ⟨d8, c8, hx8, headExt, beforeDecls⟩ := fresh_prefix hs hx0 h1 h2 h3 h4 h5 h6 h7 h8
  have hwr := decls_loop0_writes hs _ _ _ _ _ _ hloop
  simp only at hwr
  obtain ⟨es, recs, hS, hF, hext9, hidxA, hkeys, d9, c9, hx9, -, hv9⟩ :=
    hwr d8 c8 hx8 (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega)
  obtain ⟨out, dF, cF, hxF, hf, v8, v9, v10, v16⟩ :=
    fresh_suffix (pool5 := pool5) (idx := idx) (source := source) (recs := recs) hs beforeDecls hx9 hv9
      h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 ht hfin
  obtain ⟨hasc', hlook⟩ := visited_decls_agree hok hv hS
  have hkeys' : ∀ e ∈ es, e.1.val < tn.val := by
    intro e he
    have := hkeys e he
    simpa [hidx0] using this
  -- the pool sits in the stream's pools at base zero
  have hb0 : pool5.words_base.val = 0 ∧ pool5.bytes_base.val = 0 := by
    unfold Kernel.snapshot.encode.Pools.new at hp0
    cases Result.ok_injective hp0
    have e := (headExt.trans hext9).trans hextBytes
    exact ⟨by rw [e.1]; rfl, by rw [e.2.1]; rfl⟩
  rw [hidx0, show ((0#usize : Usize).val) = 0 from rfl] at hidxA
  have hF5 : List.Forall₂ (fun rec e => rec.length = 8 ∧ RecReads pool5 e.1 e.2 rec) recs es := by
    refine List.forall₂_iff_get.mpr ⟨hF.length_eq, ?_⟩
    intro i hi hj
    have hr := (List.forall₂_iff_get.mp hF).2 i hi hj
    exact ⟨hr.1, hr.2.mono hextBytes⟩
  exact fresh_write_finish hs hfp hok hxF hf hchk v8 v9 v10 v16 hF5 hb0 hidxA hasc' hkeys' hlook

end spine

end Leap.Image
