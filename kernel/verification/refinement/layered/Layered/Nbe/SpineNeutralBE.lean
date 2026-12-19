import Layered.Nbe.AllocationBE
import SessionTheory.ListLemmas

/-!
# Flat-Spine Neutral Application, Projection, and View Helpers (`SpineNeutralBE`)

Route-independent physical specs for pin `9f5a5d8b4d`'s flat-spine neutral operations and
`nbe.View` helpers used by `apply`, `project`, `step`, and `whnf`:
- `view_nat_value_spec`, `view_spine_len_spec`, `view_decl_ok`;
- `v_eq_spec`, `v_eq_true`, `v_ne_spec`, `head_eq_true`, `head_ne_false`, `slice_v_eq_true`;
- `neutral_apply_slice_spec` (handling hit, empty-spine miss, non-empty prefix miss, and
  empty-prefix miss with flat `spine_args` and `NeuIndex`);
- `neutral_proj_spec` (via `neutral_apply_slice_spec` on `Head.Proj n i s`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models

namespace Layered.Nbe

/-! ### 1. Equality Helpers (`V`, `Head`, `Slice V`) -/

theorem v_eq_spec {a b : nbe.V} {res : Bool}
    (h : nbe.V.Insts.CoreCmpPartialEqV.eq a b = ok res) : res = decide (a = b) := by
  unfold nbe.V.Insts.CoreCmpPartialEqV.eq at h
  exact (Result.ok_injective h).symm

theorem v_eq_true {a b : nbe.V}
    (h : nbe.V.Insts.CoreCmpPartialEqV.eq a b = ok true) : a = b := by
  have := v_eq_spec h
  exact of_decide_eq_true this.symm

theorem v_ne_spec {a b : nbe.V} {res : Bool}
    (h : core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV a b = ok res) :
    res = !decide (a = b) := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  dsimp only [nbe.V.Insts.CoreCmpPartialEqV] at h
  obtain ⟨eqb, heq, h⟩ := bind_eq_ok h
  have := v_eq_spec heq
  subst eqb
  exact (Result.ok_injective h).symm

theorem list_id_eq_true {a b : nbe.List}
    (h : nbe.List.Insts.CoreCmpPartialEqList.eq a b = ok true) : a = b := by
  unfold nbe.List.Insts.CoreCmpPartialEqList.eq at h
  exact of_decide_eq_true (Result.ok_injective h)

theorem class_eq_true {a b : nbe.Class}
    (h : nbe.Class.Insts.CoreCmpPartialEqClass.eq a b = ok true) : a = b := by
  cases a <;> cases b <;>
    simp [nbe.Class.Insts.CoreCmpPartialEqClass.eq, nbe.Class.read_discriminant] at h ⊢

theorem head_eq_true {a b : nbe.Head}
    (h : nbe.Head.Insts.CoreCmpPartialEqHead.eq a b = ok true) : a = b := by
  cases a <;> cases b <;>
    simp only [nbe.Head.Insts.CoreCmpPartialEqHead.eq, nbe.Head.read_discriminant] at h
  all_goals (simp at h)
  · simp only [lift, bind_ok] at h
    split at h
    · rename_i h1
      have h2 := v_eq_true h
      have h1' : _ = _ := of_decide_eq_true (by simpa [core.cmp.impls.PartialEqU32.eq] using h1)
      subst h1'; subst h2; rfl
    · simp at h
  · simp only [lift] at h
    have h1' : _ = _ := of_decide_eq_true (by simpa [core.cmp.impls.PartialEqU32.eq] using Result.ok_injective h)
    subst h1'; rfl
  · simp only [lift, bind_ok] at h
    split at h
    · rename_i h1
      split at h
      · rename_i h2
        have h3 := v_eq_true h
        have h1' : _ = _ := of_decide_eq_true (by simpa [core.cmp.impls.PartialEqU32.eq] using h1)
        have h2' : _ = _ := of_decide_eq_true (by simpa [core.cmp.impls.PartialEqU32.eq] using h2)
        subst h1'; subst h2'; subst h3; rfl
      · simp at h
    · simp at h
  · simp only [lift, bind_ok] at h
    split at h
    · rename_i h1
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      cases b1
      · simp at h
      · have h2 := list_id_eq_true hb1
        have h3 := class_eq_true h
        have h1' : _ = _ := of_decide_eq_true (by simpa [core.cmp.impls.PartialEqU32.eq] using h1)
        subst h1'; subst h2; subst h3; rfl
    · simp at h

theorem head_ne_false {a b : nbe.Head}
    (h : core.cmp.PartialEq.ne.trait_default nbe.Head.Insts.CoreCmpPartialEqHead a b = ok false) :
    a = b := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  dsimp only [nbe.Head.Insts.CoreCmpPartialEqHead] at h
  obtain ⟨eqb, heq, h⟩ := bind_eq_ok h
  cases eqb
  · simp at h
  · exact head_eq_true heq

private theorem v_list_zip_allM (xs ys : List nbe.V)
    (h : (xs.zip ys).allM (fun p => do
      let b ← core.cmp.PartialEq.ne.default nbe.V.Insts.CoreCmpPartialEqV.eq p.1 p.2
      ok (decide (¬b = true))) = ok true)
    (hlen : xs.length = ys.length) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM_cons] at h
      obtain ⟨b, hb, hrest⟩ := bind_eq_ok h
      cases b with
      | false =>
        change (ok false : Result Bool) = ok true at hrest
        exact absurd (Result.ok_injective hrest) (by decide)
      | true =>
        obtain ⟨nb, hnb, hdec⟩ := bind_eq_ok hb
        have hnbFalse : nb = false := by
          have := Result.ok_injective hdec
          cases nb <;> simp_all
        subst hnbFalse
        unfold core.cmp.PartialEq.ne.default at hnb
        obtain ⟨eqb, heqb, hneg⟩ := bind_eq_ok hnb
        have heqbTrue : eqb = true := by
          have := Result.ok_injective hneg
          cases eqb <;> simp_all
        subst heqbTrue
        have hxy := v_eq_true heqb
        subst hxy
        exact congrArg (List.cons x) (ih ys hrest (by simpa using hlen))

theorem slice_v_eq_true {s1 s2 : Slice nbe.V}
    (h : core.slice.cmp.PartialEqSlice.eq nbe.V.Insts.CoreCmpPartialEqV s1 s2 = ok true) :
    s1.val = s2.val := by
  unfold core.slice.cmp.PartialEqSlice.eq at h
  dsimp only [nbe.V.Insts.CoreCmpPartialEqV] at h
  split at h
  · rename_i hlen
    exact v_list_zip_allM s1.val s2.val h (by simpa [Slice.len] using hlen)
  · simp at h

/-! ### 2. Slice / Vec Range & Extension Helpers -/

theorem vec_index_range_spec {α : Type} {v : alloc.vec.Vec α} {a b : Usize} {sl : Slice α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v
      { start := a, «end» := b } = ok sl) :
    a.val ≤ b.val ∧ b.val ≤ v.val.length ∧ sl.val = (v.val.drop a.val).take (b.val - a.val) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index at h
  dsimp only at h
  split at h
  · rename_i hbounds
    cases Result.ok_injective h
    exact ⟨hbounds.1, hbounds.2, by simp only [Slice.from_val, List.slice]; rfl⟩
  · exact absurd h (by simp)

theorem slice_index_range_to_spec {α : Type} {s sl : Slice α} {b : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s
      { «end» := b } = ok sl) :
    b.val ≤ s.val.length ∧ sl.val = s.val.take b.val := by
  unfold core.slice.index.Slice.index at h
  dsimp only [core.slice.index.SliceIndexRangeToUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · rename_i hbounds
    cases Result.ok_injective h
    refine ⟨hbounds, ?_⟩
    simp [Slice.from_val, List.slice]
  · simp at h

theorem slice_index_range_from_spec {α : Type} {s sl : Slice α} {a : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s
      { start := a } = ok sl) :
    a.val ≤ s.val.length ∧ sl.val = s.val.drop a.val := by
  unfold core.slice.index.Slice.index at h
  dsimp only [core.slice.index.SliceIndexRangeFromUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  split at h
  · rename_i hbounds
    cases Result.ok_injective h
    refine ⟨hbounds, ?_⟩
    simp [Slice.drop, Slice.from_val]
  · simp at h

private theorem v_list_mapM_with_length (xs : List nbe.V) :
    ∀ (ys : { l' : List nbe.V // l'.length = xs.length }),
      List.mapM_with_length nbe.V.Insts.CoreCloneClone.clone xs = ok ys → ys.val = xs := by
  induction xs with
  | nil =>
    intro ys h
    unfold List.mapM_with_length at h
    cases Result.ok_injective h; rfl
  | cons x xs ih =>
    intro ys h
    unfold List.mapM_with_length at h
    simp only [nbe.V.Insts.CoreCloneClone.clone] at h
    obtain ⟨zs, hzs, h⟩ := bind_eq_ok h
    obtain ⟨a', ha', h⟩ := bind_eq_ok h
    have hxEq : x = a' := Result.ok_injective ha'
    subst a'
    cases Result.ok_injective h
    exact congrArg (List.cons x) (ih zs hzs)

private theorem v_list_clone (xs : List nbe.V)
    (ys : { l' : List nbe.V // l'.length = xs.length })
    (h : List.clone nbe.V.Insts.CoreCloneClone.clone xs = ok ys) : ys.val = xs :=
  v_list_mapM_with_length xs ys h

private theorem v_stdmodel_cloneList (xs : List nbe.V) :
    ∀ (ys : { ys : List nbe.V // ys.length = xs.length }),
      StdModel.cloneList nbe.V.Insts.CoreCloneClone xs = ok ys → ys.val = xs := by
  induction xs with
  | nil =>
    intro ys h
    unfold StdModel.cloneList at h
    cases Result.ok_injective h; rfl
  | cons x xs ih =>
    intro ys h
    unfold StdModel.cloneList at h
    simp only [nbe.V.Insts.CoreCloneClone, nbe.V.Insts.CoreCloneClone.clone, bind_ok] at h
    obtain ⟨zs, hzs, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact congrArg (List.cons x) (ih zs hzs)

theorem vec_extend_from_slice_v {v v' : alloc.vec.Vec nbe.V} {s : Slice nbe.V}
    (h : alloc.vec.Vec.extend_from_slice nbe.V.Insts.CoreCloneClone v s = ok v') :
    v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  dsimp only [nbe.V.Insts.CoreCloneClone] at h
  split at h
  · obtain ⟨cloned, hcl, h⟩ := bind_eq_ok h
    have hclEq := v_list_clone s.val cloned hcl
    cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, hclEq]
  · simp at h

theorem vec_extend_from_within_v {v v' : alloc.vec.Vec nbe.V} {a b : Usize}
    (h : alloc.vec.Vec.extend_from_within alloc.alloc.Global nbe.V.Insts.CoreCloneClone
      (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Usize) v { start := a, «end» := b } = ok v') :
    a.val ≤ b.val ∧ b.val ≤ v.val.length ∧
    v'.val = v.val ++ (v.val.drop a.val).take (b.val - a.val) := by
  unfold alloc.vec.Vec.extend_from_within at h
  simp only [core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, bind_ok] at h
  split at h
  · rename_i hbounds
    obtain ⟨cloned, hcl, h⟩ := bind_eq_ok h
    have hclEq := v_stdmodel_cloneList (List.take (b.val - a.val) (List.drop a.val v.val)) cloned hcl
    split at h
    · cases Result.ok_injective h
      refine ⟨hbounds.1, hbounds.2, ?_⟩
      simp [alloc.vec.Vec.from_val, hclEq]
    · simp at h
  · simp at h

/-! ### 3. `nbe.View` Helpers (`nat_value`, `spine_len`, `decl`) -/

theorem view_nat_value_spec {vw : nbe.View} {v : nbe.V} {a : CVal}
    {o : Option num_bigint.biguint.BigUint}
    (hr : ReadsVal ⟨vw.s, vw.env⟩ v a)
    (h : nbe.View.nat_value vw v = ok o) :
    (∀ b, o = some b → a = .nat b.val) ∧ (o = none → ∀ k, a ≠ .nat k) := by
  unfold nbe.View.nat_value at h
  obtain ⟨val, hval, h⟩ := bind_eq_ok h
  have hslot := view_val_spec hval
  cases hr with
  | nat hs hn =>
    rw [hs] at hslot; cases hslot
    simp only [lift, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [alloc.vec.Vec.index_slice_index] at hb
    unfold alloc.vec.Vec.index_usize at hb
    split at hb
    · simp at hb
    · rename_i hget
      cases Result.ok_injective hb
      rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hget
      obtain ⟨b', hb', hk⟩ := hn
      rw [hget] at hb'; cases hb'
      exact ⟨fun b he => by cases he; exact congrArg CVal.nat hk.symm, by simp⟩
  | neutral hs _ _ | lam hs _ | pi hs _ | lamType hs _ _ | sort hs _ | str hs | unused hs =>
    rw [hs] at hslot; cases hslot
    cases Result.ok_injective h
    exact ⟨by simp, by intros; simp⟩

theorem view_spine_len_spec {vw : nbe.View} {sp len : Std.U32} {es : List CVal}
    (hr : Reads ⟨vw.s, vw.env⟩ .spine sp es)
    (h : nbe.View.spine_len vw sp = ok len) :
    es.length = len.val := by
  unfold nbe.View.spine_len at h
  simp only [lift, bind_ok] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rw [alloc.vec.Vec.index_slice_index] at hs
  unfold alloc.vec.Vec.index_usize at hs
  split at hs
  · simp at hs
  · rename_i hget
    cases Result.ok_injective hs
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hget
    cases hr with
    | spine hsp hvlen hlen _ _ =>
      rw [hget] at hsp; cases hsp
      omega

theorem view_decl_ok {vw : nbe.View} {n : Std.U32} {d : env.Decl}
    (h : nbe.View.decl vw n = ok (some d)) :
    env.Environment.get_opt vw.env n = ok (some d) :=
  h

/-! ### 4. Flat-Spine `StoreExtends` & `neutral_apply_slice` / `neutral_proj` -/

theorem StoreExtends.of_neutral_alloc {s s' : nbe.Store} {env : env.Environment}
    {extraVals : List nbe.Slot} {extraSpines : List nbe.Spine} {extraArgs : List nbe.V}
    (hvals : s'.vals.val = s.vals.val ++ extraVals)
    (hspines : s'.spines.val = s.spines.val ++ extraSpines)
    (hargs : s'.spine_args.val = s.spine_args.val ++ extraArgs)
    (henvs : s'.envs = s.envs) (hframes : s'.frame_values = s.frame_values)
    (hlists : s'.lists = s.lists) (hnats : s'.nats = s.nats)
    (hsubsts : s'.substs = s.substs) (hlocals : s'.locals = s.locals)
    (hu : s'.u = s.u) :
    StoreExtends ⟨s, env⟩ ⟨s', env⟩ where
  levels := by rw [hu]; exact fun _ _ h => h
  vals := fun i x hx => by
    simp only [Rd.slotVal, hvals] at hx ⊢
    rcases Option.map_eq_some_iff.mp hx with ⟨sl, hsl, rfl⟩
    rw [list_getElem?_append_left_some hsl]; rfl
  envs := by simp only [Rd.envAt, henvs]; exact fun _ _ h => h
  spines := fun i x hx => by rw [hspines]; exact list_getElem?_append_left_some hx
  spine_args := fun i x hx => by rw [hargs]; exact list_getElem?_append_left_some hx
  frame_values := by rw [hframes]; exact fun _ _ h => h
  lists := by rw [hlists]; exact fun _ _ h => h
  nats := by rw [hnats]; exact fun _ _ h => h
  substs := by rw [hsubsts]; exact fun _ _ h => h
  locals := by rw [hlocals]; exact fun _ _ h => h

/-- The concrete list of value handles stored in spine `sp`. -/
def SpineHandles (R : Rd) (sp : Std.U32) (vs : List nbe.V) : Prop :=
  ∃ node, R.s.spines.val[sp.val]? = some node ∧
    vs.length = node.len.val ∧
    ∀ (k : Nat) (hk : k < vs.length), R.s.spine_args.val[node.start.val + k]? = some (vs[k]'hk)

theorem SpineHandles.functional {R : Rd} {sp : Std.U32} {vs₁ vs₂ : List nbe.V}
    (h₁ : SpineHandles R sp vs₁) (h₂ : SpineHandles R sp vs₂) : vs₁ = vs₂ := by
  obtain ⟨n1, hn1, hl1, ha1⟩ := h₁
  obtain ⟨n2, hn2, hl2, ha2⟩ := h₂
  rw [hn1] at hn2; cases hn2
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro k hk1 hk2
  have h1 := ha1 k hk1
  have h2 := ha2 k hk2
  rw [h1] at h2
  exact Option.some.inj h2

theorem SpineHandles.mono {R R' : Rd} {sp : Std.U32} {vs : List nbe.V}
    (h : SpineHandles R sp vs) (hx : StoreExtends R R') : SpineHandles R' sp vs := by
  obtain ⟨node, hnd, hlen, hargs⟩ := h
  exact ⟨node, hx.spines _ _ hnd, hlen, fun k hk => hx.spine_args _ _ (hargs k hk)⟩

private theorem forall₂_of_getElem {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} (hl : xs.length = ys.length),
      (∀ (k : Nat) (hk : k < xs.length), P (xs[k]'hk) (ys[k]'(hl ▸ hk))) →
      List.Forall₂ P xs ys
  | [], [], _, _ => .nil
  | _ :: xs, _ :: ys, hl, hp =>
    .cons (hp 0 (Nat.zero_lt_succ _))
      (forall₂_of_getElem (by simpa using hl) (fun k hk => hp (k + 1) (Nat.succ_lt_succ hk)))

theorem SpineHandles.of_reads {R : Rd} {sp : Std.U32} {args : List CVal}
    (h : Reads R .spine sp args) : ∃ vs, SpineHandles R sp vs ∧ List.Forall₂ (ReadsVal R) vs args := by
  cases h with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    exact ⟨vs, ⟨node, hnd, hvlen, hargs⟩, forall₂_of_getElem hlen hreads⟩

theorem SpineHandles.zero {R : Rd} {st : Std.U32}
    (h0 : R.s.spines.val[0]? = some ⟨st, 0#u32⟩) : SpineHandles R 0#u32 [] :=
  ⟨⟨st, 0#u32⟩, h0, rfl, fun _ hk => nomatch hk⟩

/-- Reading a neutral value slot from `neutral_apply_slice`'s probe hit predicate. -/
private theorem neutral_apply_hit_reads {e : nbe.Engine} {head : nbe.Head} {prefix_sp : Std.U32}
    {extra : Slice nbe.V} {v : nbe.V} {ch : CHead} {base extraCodes : List CVal}
    {ps : nbe.Spine} {pstart plen total : Usize}
    (hps : e.s.spines.val[prefix_sp.val]? = some ps)
    (hpstart : pstart.val = ps.start.val) (hplen : plen.val = ps.len.val)
    (htotal : total.val = plen.val + extra.val.length)
    (hhead : Reads (EngineRd e) .head head ch)
    (hsp : Reads (EngineRd e) .spine prefix_sp base)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (hcall : nbe.Engine.neutral_apply_slice.closure.Insts.CoreOpsFunctionFnTupleVBool.call
      (e.s.vals, head, e.s.spines, total, e.s.spine_args, pstart, plen, extra) v = ok true) :
    (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
      ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e) sp' (bvs ++ extra.val)) ∧
    ReadsVal (EngineRd e) v (.neutral ch (base ++ extraCodes)) := by
  unfold nbe.Engine.neutral_apply_slice.closure.Insts.CoreOpsFunctionFnTupleVBool.call at hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨slot, hslot, hcall⟩ := bind_eq_ok hcall
  rw [alloc.vec.Vec.index_slice_index] at hslot
  unfold alloc.vec.Vec.index_usize at hslot
  split at hslot
  · simp at hslot
  · rename_i hgetSlot
    cases Result.ok_injective hslot
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hgetSlot
    cases hval : slot.val with
    | Neutral h1 sp1 =>
      rw [hval] at hcall
      dsimp only at hcall
      obtain ⟨hne, hneCall, hcall1⟩ := bind_eq_ok hcall
      cases hne with
      | true => simp at hcall1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall1
        have hhEq : h1 = head := head_ne_false hneCall
        subst h1
        obtain ⟨spNode, hspNode, hcall2⟩ := bind_eq_ok hcall1
        clear hcall
        have hcall := hcall2
        clear hcall2
        rw [alloc.vec.Vec.index_slice_index] at hspNode
        unfold alloc.vec.Vec.index_usize at hspNode
        split at hspNode
        · simp at hspNode
        · rename_i hgetSp
          cases Result.ok_injective hspNode
          rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hgetSp
          by_cases hlenEq : (UScalar.cast .Usize spNode.len) != total
          · simp [hlenEq] at hcall
          · simp only [hlenEq] at hcall
            have hspLen : spNode.len.val = total.val := by
              have hne' : (UScalar.cast .Usize spNode.len).val = total.val := by
                simpa [bne_iff_ne] using hlenEq
              rwa [cast_u32_usize_val] at hne'
            obtain ⟨endSp, hendSp, hcall⟩ := bind_eq_ok hcall
            have hendSpVal := spine_end_val hendSp
            obtain ⟨stored, hstored, hcall⟩ := bind_eq_ok hcall
            obtain ⟨_, hstoredHi, hstoredVal⟩ := vec_index_range_spec hstored
            rw [hendSpVal] at hstoredHi
            rw [cast_u32_usize_val, hendSpVal] at hstoredVal
            obtain ⟨pref, hpref, hcall⟩ := bind_eq_ok hcall
            obtain ⟨hprefLo, hprefHi, hprefVal⟩ := vec_index_range_spec hpref
            have hendPreVal := usize_wrapping_add_val_of_le pstart plen hprefLo
            rw [hendPreVal] at hprefVal
            obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
            obtain ⟨_, hs3Val⟩ := slice_index_range_to_spec hs3
            obtain ⟨b1, hb1, hcall⟩ := bind_eq_ok hcall
            cases b1 with
            | false => simp at hcall
            | true =>
              simp only [↓reduceIte] at hcall
              have hs3Eq : s3.val = pref.val := slice_v_eq_true hb1
              obtain ⟨s4, hs4, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, hs4Val⟩ := slice_index_range_from_spec hs4
              have hs4Eq : s4.val = extra.val := slice_v_eq_true hcall
              have hslotVal : (EngineRd e).slotVal v = some (.Neutral head sp1) := by
                simp [Rd.slotVal, hgetSlot, hval]
              have hstoredLen : stored.val.length = spNode.len.val := by
                rw [hstoredVal, List.length_take, List.length_drop]
                omega
              have hstoredGet : ∀ (k : Nat) (hk : k < spNode.len.val),
                  e.s.spine_args.val[spNode.start.val + k]? = stored.val[k]? := by
                intro k hk
                rw [hstoredVal, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
              have hspHandles : ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs →
                  SpineHandles (EngineRd e) sp1 (bvs ++ extra.val) := by
                intro bvs ⟨ps', hps', hbvLen, hbaseArgs⟩
                rw [hps] at hps'; cases hps'
                refine ⟨spNode, hgetSp, by simp [List.length_append, hbvLen, hspLen, htotal, hplen], ?_⟩
                intro k hk
                rw [hstoredGet k (by simp [List.length_append, hbvLen] at hk; omega)]
                by_cases hkPre : k < plen.val
                · have hgetS3 : stored.val[k]? = s3.val[k]? := by
                    rw [hs3Val, List.getElem?_take_of_lt hkPre]
                  have hgetPref : pref.val[k]? = e.s.spine_args.val[ps.start.val + k]? := by
                    rw [hprefVal, List.getElem?_take_of_lt (by omega), List.getElem?_drop, hpstart]
                  rw [hgetS3, hs3Eq, hgetPref, hbaseArgs k (by omega), List.getElem_append_left (by omega)]
                · have hkEx : k - plen.val < extra.val.length := by
                    simp [List.length_append, hbvLen] at hk; omega
                  have hgetS4 : stored.val[k]? = s4.val[k - plen.val]? := by
                    rw [hs4Val, List.getElem?_drop]; congr 1; omega
                  rw [hgetS4, hs4Eq, List.getElem?_eq_getElem hkEx, List.getElem_append_right (by omega)]
                  congr 2; omega
              refine ⟨⟨sp1, hslotVal, hspHandles⟩, .neutral hslotVal hhead ?_⟩
              cases hsp with
              | @spine _ ps' bvs _ hps' hbvLen hbaseLen hbaseArgs hbaseReads =>
                rw [hps] at hps'; cases hps'
                have hextraLen : extraCodes.length = extra.val.length :=
                  (List.Forall₂.length_eq hextra).symm
                have hlenMatch : stored.val.length = (base ++ extraCodes).length := by
                  simp only [List.length_append, hstoredLen, hspLen, htotal, hplen, hextraLen]
                  omega
                refine .spine (vs := stored.val) hgetSp hstoredLen hlenMatch ?_ ?_
                · intro k hk
                  rw [hstoredGet k (by omega), List.getElem?_eq_getElem hk]
                · intro k hk
                  by_cases hkPre : k < plen.val
                  · have hgetS3 : stored.val[k]? = s3.val[k]? := by
                      rw [hs3Val, List.getElem?_take_of_lt hkPre]
                    have hgetPref : pref.val[k]? = e.s.spine_args.val[ps.start.val + k]? := by
                      rw [hprefVal, List.getElem?_take_of_lt (by omega), List.getElem?_drop, hpstart]
                    have hvalEq : stored.val[k]'hk = bvs[k]'(by omega) := by
                      have h1 : stored.val[k]? = some (stored.val[k]'hk) := List.getElem?_eq_getElem hk
                      rw [hgetS3, hs3Eq, hgetPref, hbaseArgs k (by omega)] at h1
                      exact (Option.some.inj h1).symm
                    have hcodeEq : (base ++ extraCodes)[k]'(hlenMatch ▸ hk) = base[k]'(by omega) :=
                      List.getElem_append_left (by omega)
                    rw [hcodeEq, hvalEq]
                    exact hbaseReads k (by omega)
                  · have hkEx : k - plen.val < extra.val.length := by omega
                    have hgetS4 : stored.val[k]? = s4.val[k - plen.val]? := by
                      rw [hs4Val, List.getElem?_drop]
                      congr 1; omega
                    have hvalEq : stored.val[k]'hk = extra.val[k - plen.val]'hkEx := by
                      have h1 : stored.val[k]? = some (stored.val[k]'hk) := List.getElem?_eq_getElem hk
                      rw [hgetS4, hs4Eq, List.getElem?_eq_getElem hkEx] at h1
                      exact (Option.some.inj h1).symm
                    have hcodeEq : (base ++ extraCodes)[k]'(hlenMatch ▸ hk) =
                        extraCodes[k - plen.val]'(by omega) := by
                      rw [List.getElem_append_right (by omega)]
                      congr 1; omega
                    rw [hcodeEq, hvalEq]
                    exact List.Forall₂.getElem hextra (k - plen.val) hkEx (by omega)
    | _ =>
      rw [hval] at hcall
      simp at hcall

private theorem spines_append_nonzero {ss ss' : List nbe.Spine} {st len : Std.U32}
    (happ : ss' = ss ++ [⟨st, len⟩]) (hlen : len.val ≠ 0) :
    ∀ (idx : Nat) (nd : nbe.Spine), ss'[idx]? = some nd → nd.len = 0#u32 → ss[idx]? = some nd := by
  intro idx nd hget hzero
  rw [happ] at hget
  by_cases hlt : idx < ss.length
  · rwa [List.getElem?_append_left hlt] at hget
  · rw [List.getElem?_append_right (Nat.not_lt.mp hlt)] at hget
    have hsub : idx - ss.length = 0 := by
      cases h : idx - ss.length with
      | zero => rfl
      | succ k => simp [h] at hget
    rw [hsub] at hget
    simp at hget
    rw [← hget] at hzero
    exact absurd (congrArg UScalar.val hzero) hlen

private theorem neutral_apply_head_hit_reads {e : nbe.Engine}
    {head : nbe.Head} {extra : Slice nbe.V}
    {v : nbe.V} {ch : CHead} {extraCodes : List CVal}
    (hsp0 : ∃ st, e.s.spines.val[0]? = some ⟨st, 0#u32⟩)
    (hhead : Reads (EngineRd e) .head head ch)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (hcall : nbe.Engine.neutral_apply_head.closure.Insts.CoreOpsFunctionFnTupleVBool.call
      (e.s.vals, head, Slice.len extra, e.s.spines, e.s.spine_args, extra) v = ok true) :
    (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
      SpineHandles (EngineRd e) sp' extra.val) ∧
    ReadsVal (EngineRd e) v (.neutral ch extraCodes) := by
  unfold nbe.Engine.neutral_apply_head.closure.Insts.CoreOpsFunctionFnTupleVBool.call at hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨slot, hslot, hcall⟩ := bind_eq_ok hcall
  rw [alloc.vec.Vec.index_slice_index] at hslot
  unfold alloc.vec.Vec.index_usize at hslot
  split at hslot
  · simp at hslot
  · rename_i hgetSlot
    cases Result.ok_injective hslot
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hgetSlot
    cases hval : slot.val with
    | Neutral head1 sp1 =>
      rw [hval] at hcall
      obtain ⟨bNe, hbNe, hcall1⟩ := bind_eq_ok hcall
      cases bNe with
      | true => simp at hcall1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall1
        have hheadEq : head1 = head := head_ne_false hbNe
        subst head1
        clear hcall; have hcall := hcall1; clear hcall1
        have hslotVal : (EngineRd e).slotVal v = some (.Neutral head sp1) := by
          simp [Rd.slotVal, hgetSlot, hval]
        by_cases htot0 : Slice.len extra = 0#usize
        · simp only [htot0, ↓reduceIte] at hcall
          have hsp1Zero : sp1 = 0#u32 := by
            have hd := Result.ok_injective hcall
            simpa using hd
          subst hsp1Zero
          have hextraNil : extra.val = [] := List.eq_nil_of_length_eq_zero (congrArg UScalar.val htot0)
          have hcodesNil : extraCodes = [] := by
            have := List.Forall₂.length_eq hextra
            rw [hextraNil] at this
            exact List.eq_nil_of_length_eq_zero this.symm
          obtain ⟨st0, hst0⟩ := hsp0
          refine ⟨⟨0#u32, hslotVal, ?_⟩, ?_⟩
          · rw [hextraNil]; exact SpineHandles.zero hst0
          · rw [hcodesNil]; exact .neutral hslotVal hhead (Reads.spine_zero hst0)
        · simp only [htot0, ↓reduceIte] at hcall
          obtain ⟨spNode, hspNode, hcall⟩ := bind_eq_ok hcall
          rw [alloc.vec.Vec.index_slice_index] at hspNode
          unfold alloc.vec.Vec.index_usize at hspNode
          split at hspNode
          · simp at hspNode
          · rename_i hgetSp
            cases Result.ok_injective hspNode
            rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hgetSp
            by_cases hlenEq : UScalar.cast .Usize spNode.len = Slice.len extra
            · simp only [hlenEq, ↓reduceIte] at hcall
              have hspLen : spNode.len.val = extra.val.length := by
                have := congrArg UScalar.val hlenEq
                rwa [cast_u32_usize_val] at this
              obtain ⟨endSp, hendSp, hcall⟩ := bind_eq_ok hcall
              have hendSpVal := spine_end_val hendSp
              obtain ⟨stored, hstored, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, hstoredHi, hstoredVal⟩ := vec_index_range_spec hstored
              rw [hendSpVal] at hstoredHi
              rw [cast_u32_usize_val, hendSpVal] at hstoredVal
              have hstoredEq : stored.val = extra.val := slice_v_eq_true hcall
              have hstoredLen : stored.val.length = spNode.len.val := by
                rw [hstoredVal, List.length_take, List.length_drop]; omega
              have hstoredGet : ∀ (k : Nat) (hk : k < spNode.len.val),
                  e.s.spine_args.val[spNode.start.val + k]? = stored.val[k]? := by
                intro k hk
                rw [hstoredVal, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
              have hextraLen : extraCodes.length = extra.val.length :=
                (List.Forall₂.length_eq hextra).symm
              refine ⟨⟨sp1, hslotVal, ⟨spNode, hgetSp, hspLen.symm, fun k hk => ?_⟩⟩,
                .neutral hslotVal hhead (.spine (vs := extra.val) hgetSp hspLen.symm hextraLen.symm ?_ ?_)⟩
              · rw [hstoredGet k (by omega), hstoredEq, List.getElem?_eq_getElem hk]
              · intro k hk
                rw [hstoredGet k (by omega), hstoredEq, List.getElem?_eq_getElem hk]
              · intro k hk
                exact List.Forall₂.getElem hextra k hk (by omega)
            · simp only [hlenEq, ↓reduceIte] at hcall
              cases Result.ok_injective hcall
    | _ =>
      rw [hval] at hcall
      simp at hcall

private theorem neutral_push_insert_step {e0 e1 : nbe.Engine}
    {ni ni1 : nbe.env_index.IdIndex nbe.V} {slot : Usize} {hash : Std.U32}
    {head : nbe.Head} {sp : Std.U32} {v : nbe.V}
    (hpush : nbe.Engine.push e0 (.Neutral head sp) = ok (v, e1))
    (hins : nbe.env_index.IdIndex.insert_at nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
      e1.s.neus slot hash v = ok ni1)
    (hne : e0.s.vals.val ≠ [])
    (hneus : e0.s.neus = ni)
    (hniReady : IdIndexReady ni)
    (hvacant : ni.slots.val[slot.val]? = some 0#u32) :
    v.val = e0.s.vals.val.length ∧
    e1.s.vals.val = e0.s.vals.val ++ [⟨.Neutral head sp, nbe.NONE, nbe.NONE⟩] ∧
    e1 = { e0 with s := { e0.s with vals := e1.s.vals } } ∧
    e1.s.vals.val.length ≤ U32.max ∧
    IdIndexReady ni1 := by
  obtain ⟨hvLen, hvalsEq, -, he1Eq, -, -⟩ := push_spec hpush
  have hneus1 : e1.s.neus = ni := by rw [he1Eq]; exact hneus
  rw [hneus1] at hins
  change v.val = e0.s.vals.val.length at hvLen
  have nonzero : v.val ≠ 0 := by
    rw [hvLen]
    exact (List.length_pos_of_ne_nil hne).ne'
  have live : v ≠ 0#u32 := fun zero => nonzero (congrArg UScalar.val zero)
  have bound : e1.s.vals.val.length ≤ U32.max := by
    rw [hvalsEq]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [← hvLen]
    exact Nat.succ_le_of_lt (push_slot_bound hpush)
  obtain ⟨hni1Ready, _⟩ := id_index_insert_spec vCodec hniReady hvacant live hins
  exact ⟨hvLen, hvalsEq, he1Eq, bound, hni1Ready⟩

private theorem neutral_apply_head_vacant_empty {e e' : nbe.Engine} {head : nbe.Head}
    {extra : Slice nbe.V} {v : nbe.V} {ch : CHead} {extraCodes : List CVal}
    {ni : nbe.env_index.IdIndex nbe.V} {slot : Usize} {hash : Std.U32}
    (hcl : StoreClearable e.s)
    (initialized : e.s.vals.val ≠ [] ∧ e.s.envs.val ≠ [])
    (hsp0 : ∃ st, e.s.spines.val[0]? = some ⟨st, 0#u32⟩)
    (hhead : Reads (EngineRd e) .head head ch)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (hniReady : IdIndexReady ni)
    (hvacant : ni.slots.val[slot.val]? = some 0#u32)
    (htot0 : Slice.len extra = 0#usize)
    (h : (do
      let (v', e1) ← nbe.Engine.push { e with s := { e.s with neus := ni } } (.Neutral head 0#u32)
      let ni1 ← nbe.env_index.IdIndex.insert_at nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
        e1.s.neus slot hash v'
      ok (v', { e1 with s := { e1.s with neus := ni1 } })) = ok (v, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ReadsVal (EngineRd e') v (.neutral ch extraCodes) ∧
    e' = { e with s := { e.s with vals := e'.s.vals, spines := e'.s.spines,
                                  spine_args := e'.s.spine_args, neus := e'.s.neus } } ∧
    (∀ (idx : Nat) (nd : nbe.Spine), e'.s.spines.val[idx]? = some nd → nd.len = 0#u32 → e.s.spines.val[idx]? = some nd) ∧
    ((e'.s.vals = e.s.vals ∧ (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
        SpineHandles (EngineRd e') sp' extra.val)) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ sp', e'.s.vals.val = e.s.vals.val ++ [⟨.Neutral head sp', nbe.NONE, nbe.NONE⟩] ∧
        SpineHandles (EngineRd e') sp' extra.val)) := by
  obtain ⟨⟨v', e1⟩, hpush, h⟩ := bind_eq_ok h
  obtain ⟨ni1, hins, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hvLen, hvalsEq, he1Eq, bound, hni1Ready⟩ :=
    neutral_push_insert_step hpush hins initialized.1 rfl hniReady hvacant
  have hret : ({ e1 with s := { e1.s with neus := ni1 } } : nbe.Engine) =
      { e with s := { e.s with vals := e1.s.vals, neus := ni1 } } := by rw [he1Eq]
  rw [hret]
  have hext : StoreExtends (EngineRd e)
      (EngineRd { e with s := { e.s with vals := e1.s.vals, neus := ni1 } }) :=
    StoreExtends.of_vals_append hvalsEq rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hextraNil : extra.val = [] := List.eq_nil_of_length_eq_zero (congrArg UScalar.val htot0)
  have hcodesNil : extraCodes = [] := by
    have := List.Forall₂.length_eq hextra
    rw [hextraNil] at this
    exact List.eq_nil_of_length_eq_zero this.symm
  obtain ⟨st0, hst0⟩ := hsp0
  have hslotNew : (EngineRd { e with s := { e.s with vals := e1.s.vals, neus := ni1 } }).slotVal v =
      some (.Neutral head 0#u32) := by
    simp [Rd.slotVal, hvalsEq, hvLen]
  exact ⟨hext, { hcl with
    neus := hni1Ready
    valsBound := bound
    initialized := fun _ => ⟨by simp [hvalsEq], initialized.2⟩ },
    by rw [hcodesNil]; exact .neutral hslotNew (hhead.mono hext) (Reads.spine_zero hst0),
    rfl, fun _ _ h _ => h,
    .inr ⟨hvLen, 0#u32, hvalsEq, by rw [hextraNil]; exact SpineHandles.zero (hext.spines _ _ hst0)⟩⟩

private theorem neutral_apply_head_vacant_nonempty {e e' : nbe.Engine} {head : nbe.Head}
    {extra : Slice nbe.V} {v : nbe.V} {ch : CHead} {extraCodes : List CVal}
    {ni : nbe.env_index.IdIndex nbe.V} {slot : Usize} {hash : Std.U32}
    (hcl : StoreClearable e.s)
    (initialized : e.s.vals.val ≠ [] ∧ e.s.envs.val ≠ [])
    (hhead : Reads (EngineRd e) .head head ch)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (hniReady : IdIndexReady ni)
    (hvacant : ni.slots.val[slot.val]? = some 0#u32)
    (htot0 : ¬Slice.len extra = 0#usize)
    (h : (do
      let i := alloc.vec.Vec.len e.s.spine_args
      let start ← nbe.id i
      let len ← nbe.id (Slice.len extra)
      let o ← lift (U32.checked_add start len)
      let b := core.option.Option.is_some o
      massert b
      let sa1 ← alloc.vec.Vec.extend_from_slice nbe.V.Insts.CoreCloneClone
        e.s.spine_args extra
      let i1 := alloc.vec.Vec.len e.s.spines
      let spId ← nbe.id i1
      let spines1 ← alloc.vec.Vec.push e.s.spines ({ start, len } : nbe.Spine)
      let (v', e1) ← nbe.Engine.push
        { e with s := { e.s with spines := spines1, spine_args := sa1, neus := ni } }
        (.Neutral head spId)
      let ni1 ← nbe.env_index.IdIndex.insert_at nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
        e1.s.neus slot hash v'
      ok (v', { e1 with s := { e1.s with neus := ni1 } })) = ok (v, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ReadsVal (EngineRd e') v (.neutral ch extraCodes) ∧
    e' = { e with s := { e.s with vals := e'.s.vals, spines := e'.s.spines,
                                  spine_args := e'.s.spine_args, neus := e'.s.neus } } ∧
    (∀ (idx : Nat) (nd : nbe.Spine), e'.s.spines.val[idx]? = some nd → nd.len = 0#u32 → e.s.spines.val[idx]? = some nd) ∧
    ((e'.s.vals = e.s.vals ∧ (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
        SpineHandles (EngineRd e') sp' extra.val)) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ sp', e'.s.vals.val = e.s.vals.val ++ [⟨.Neutral head sp', nbe.NONE, nbe.NONE⟩] ∧
        SpineHandles (EngineRd e') sp' extra.val)) := by
  obtain ⟨startId, hstartId, h⟩ := bind_eq_ok h
  obtain ⟨totId, htotId, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨sa1, hsa1, h⟩ := bind_eq_ok h
  obtain ⟨spId, hspId, h⟩ := bind_eq_ok h
  obtain ⟨spines1, hspines1, h⟩ := bind_eq_ok h
  obtain ⟨⟨v', e1⟩, hpush, h⟩ := bind_eq_ok h
  obtain ⟨ni1, hins, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hstartVal : startId.val = e.s.spine_args.val.length := by
    simpa [alloc.vec.Vec.len] using (nbe_id_spec hstartId).1
  have hsa1Val : sa1.val = e.s.spine_args.val ++ extra.val :=
    vec_extend_from_slice_v hsa1
  have hspVal : spId.val = e.s.spines.val.length := by
    simpa [alloc.vec.Vec.len] using (nbe_id_spec hspId).1
  have htotIdVal : totId.val = extra.val.length := (nbe_id_spec htotId).1
  have hspinesVal : spines1.val = e.s.spines.val ++ [⟨startId, totId⟩] :=
    vec_push_eq hspines1
  obtain ⟨hvLen, hvalsEq, he1Eq, bound, hni1Ready⟩ :=
    neutral_push_insert_step hpush hins initialized.1 rfl hniReady hvacant
  have hret : ({ e1 with s := { e1.s with neus := ni1 } } : nbe.Engine) =
      { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } } := by
    rw [he1Eq]
  rw [hret]
  have hext : StoreExtends (EngineRd e)
      (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } }) :=
    StoreExtends.of_neutral_alloc hvalsEq hspinesVal hsa1Val rfl rfl rfl rfl rfl rfl rfl
  have hslotNew : (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } }).slotVal v =
      some (.Neutral head spId) := by
    simp [Rd.slotVal, hvalsEq, hvLen]
  have hextraLen : extraCodes.length = extra.val.length :=
    (List.Forall₂.length_eq hextra).symm
  have hspGetNew : spines1.val[spId.val]? = some ⟨startId, totId⟩ := by
    rw [hspinesVal, hspVal, List.getElem?_append_right (Nat.le_refl _)]; simp
  have hspNew : Reads (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } })
      .spine spId extraCodes := by
    refine .spine (vs := extra.val) hspGetNew htotIdVal.symm hextraLen.symm ?_ ?_
    · intro k hk
      rw [hsa1Val, hstartVal, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hk
    · intro k hk
      exact (List.Forall₂.getElem hextra k hk (by omega)).mono hext
  have hspHandlesNew : SpineHandles (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } })
      spId extra.val := by
    refine ⟨⟨startId, totId⟩, hspGetNew, htotIdVal.symm, fun k hk => ?_⟩
    rw [hsa1Val, hstartVal, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hk
  exact ⟨hext, { hcl with
    neus := hni1Ready
    valsBound := bound
    initialized := fun _ => ⟨by simp [hvalsEq], initialized.2⟩ },
    .neutral hslotNew (hhead.mono hext) hspNew, rfl,
    spines_append_nonzero hspinesVal (fun hz => htot0 (UScalar.eq_of_val_eq (by change extra.val.length = 0; rw [← htotIdVal]; exact hz))),
    .inr ⟨hvLen, spId, hvalsEq, hspHandlesNew⟩⟩

/-- Full specification of `nbe.Engine.neutral_apply_head` on flat spines and `NeuIndex`. -/
theorem neutral_apply_head_spec {e e' : nbe.Engine} {head : nbe.Head}
    {extra : Slice nbe.V} {v : nbe.V} {ch : CHead} {extraCodes : List CVal}
    (hcl : StoreClearable e.s)
    (hsp0 : ∃ st, e.s.spines.val[0]? = some ⟨st, 0#u32⟩)
    (hhead : Reads (EngineRd e) .head head ch)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (h : nbe.Engine.neutral_apply_head e head extra = ok (v, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ReadsVal (EngineRd e') v (.neutral ch extraCodes) ∧
    e' = { e with s := { e.s with vals := e'.s.vals, spines := e'.s.spines,
                                  spine_args := e'.s.spine_args, neus := e'.s.neus } } ∧
    (∀ (idx : Nat) (nd : nbe.Spine), e'.s.spines.val[idx]? = some nd → nd.len = 0#u32 → e.s.spines.val[idx]? = some nd) ∧
    ((e'.s.vals = e.s.vals ∧ (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
        SpineHandles (EngineRd e') sp' extra.val)) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ sp', e'.s.vals.val = e.s.vals.val ++ [⟨.Neutral head sp', nbe.NONE, nbe.NONE⟩] ∧
        SpineHandles (EngineRd e') sp' extra.val)) := by
  have initialized := hcl.initialized (by
    obtain ⟨_, zero⟩ := hsp0
    intro empty
    simp [empty] at zero)
  unfold nbe.Engine.neutral_apply_head at h
  obtain ⟨hash, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨probe, ni⟩, hprobe, h⟩ := bind_eq_ok h
  obtain ⟨hniReady, _, hprobeRes⟩ := id_index_probe_spec vCodec _ _ hcl.neus hprobe
  cases probe with
  | Found vf =>
    cases Result.ok_injective h
    obtain ⟨⟨sp', hslot', hspH⟩, hreads⟩ := neutral_apply_head_hit_reads hsp0 hhead hextra hprobeRes.2
    have hext : StoreExtends (EngineRd e) (EngineRd { e with s := { e.s with neus := ni } }) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨hext, { hcl with neus := hniReady }, hreads.mono hext, rfl, fun _ _ h _ => h,
      .inl ⟨rfl, sp', hslot', hspH.mono hext⟩⟩
  | Vacant slot =>
    change (if Slice.len extra = 0#usize then _ else _) = ok (v, e') at h
    by_cases htot0 : Slice.len extra = 0#usize
    · simp only [htot0, ↓reduceIte] at h
      exact neutral_apply_head_vacant_empty hcl initialized hsp0 hhead hextra hniReady hprobeRes htot0 h
    · simp only [htot0, ↓reduceIte] at h
      exact neutral_apply_head_vacant_nonempty hcl initialized hhead hextra hniReady hprobeRes htot0 h

private theorem neutral_apply_slice_vacant_zero {e e' : nbe.Engine} {head : nbe.Head} {prefix_sp : Std.U32}
    {extra : Slice nbe.V} {v : nbe.V} {ch : CHead} {base extraCodes : List CVal}
    {ps : nbe.Spine} {total : Usize}
    {ni : nbe.env_index.IdIndex nbe.V} {slot : Usize} {hash : Std.U32}
    (hcl : StoreClearable e.s)
    (initialized : e.s.vals.val ≠ [] ∧ e.s.envs.val ≠ [])
    (hsp0 : ∃ st, e.s.spines.val[0]? = some ⟨st, 0#u32⟩)
    (hhead : Reads (EngineRd e) .head head ch)
    (hsp : Reads (EngineRd e) .spine prefix_sp base)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (hpsGet : e.s.spines.val[prefix_sp.val]? = some ps)
    (htotalVal : total.val = ps.len.val + extra.val.length)
    (hniReady : IdIndexReady ni)
    (hvacant : ni.slots.val[slot.val]? = some 0#u32)
    (htot0 : total = 0#usize)
    (h : (do
      let (v', e1) ← nbe.Engine.push { e with s := { e.s with neus := ni } } (.Neutral head 0#u32)
      let ni1 ← nbe.env_index.IdIndex.insert_at nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
        e1.s.neus slot hash v'
      ok (v', { e1 with s := { e1.s with neus := ni1 } })) = ok (v, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ReadsVal (EngineRd e') v (.neutral ch (base ++ extraCodes)) ∧
    e' = { e with s := { e.s with vals := e'.s.vals, spines := e'.s.spines,
                                  spine_args := e'.s.spine_args, neus := e'.s.neus } } ∧
    (∀ (idx : Nat) (nd : nbe.Spine), e'.s.spines.val[idx]? = some nd → nd.len = 0#u32 → e.s.spines.val[idx]? = some nd) ∧
    ((e'.s.vals = e.s.vals ∧ (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
        ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e') sp' (bvs ++ extra.val))) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ sp', e'.s.vals.val = e.s.vals.val ++ [⟨.Neutral head sp', nbe.NONE, nbe.NONE⟩] ∧
        ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e') sp' (bvs ++ extra.val))) := by
  obtain ⟨⟨v', e1⟩, hpush, h⟩ := bind_eq_ok h
  obtain ⟨ni1, hins, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have htot0Val : ps.len.val + extra.val.length = 0 := by
    have h0 : total.val = 0 := congrArg UScalar.val htot0
    omega
  obtain ⟨hvLen, hvalsEq, he1Eq, bound, hni1Ready⟩ :=
    neutral_push_insert_step hpush hins initialized.1 rfl hniReady hvacant
  have hret : ({ e1 with s := { e1.s with neus := ni1 } } : nbe.Engine) =
      { e with s := { e.s with vals := e1.s.vals, neus := ni1 } } := by rw [he1Eq]
  rw [hret]
  have hext : StoreExtends (EngineRd e)
      (EngineRd { e with s := { e.s with vals := e1.s.vals, neus := ni1 } }) :=
    StoreExtends.of_vals_append hvalsEq rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hbaseNil : base = [] := by
    cases hsp with
    | spine hps' hbvLen hbl _ _ =>
      rw [hpsGet] at hps'; cases hps'
      exact List.eq_nil_of_length_eq_zero (by omega)
  have hextraNil : extraCodes = [] := by
    have := List.Forall₂.length_eq hextra
    exact List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨st0, hst0⟩ := hsp0
  have hslotNew : (EngineRd { e with s := { e.s with vals := e1.s.vals, neus := ni1 } }).slotVal v =
      some (.Neutral head 0#u32) := by
    simp [Rd.slotVal, hvalsEq, hvLen]
  have hreadsNew : ReadsVal (EngineRd { e with s := { e.s with vals := e1.s.vals, neus := ni1 } })
      v (.neutral ch (base ++ extraCodes)) := by
    rw [hbaseNil, hextraNil, List.append_nil]
    exact .neutral hslotNew (hhead.mono hext) (Reads.spine_zero hst0)
  exact ⟨hext, { hcl with
    neus := hni1Ready
    valsBound := bound
    initialized := fun _ => ⟨by simp [hvalsEq], initialized.2⟩ }, hreadsNew, rfl, fun _ _ h _ => h,
    .inr ⟨hvLen, 0#u32, hvalsEq, fun bvs ⟨ps', hps', hbvLen, _⟩ => by
      rw [hpsGet] at hps'; cases hps'
      have hb0 : bvs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have he0 : extra.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hb0, he0]; exact SpineHandles.zero (hext.spines _ _ hst0)⟩⟩

private theorem neutral_apply_slice_vacant_pos {e e' : nbe.Engine} {head : nbe.Head} {prefix_sp : Std.U32}
    {extra : Slice nbe.V} {v : nbe.V} {ch : CHead} {base extraCodes : List CVal}
    {ps : nbe.Spine} {total i2 : Usize} {startId totId : Std.U32}
    {ni : nbe.env_index.IdIndex nbe.V} {slot : Usize} {hash : Std.U32}
    (hcl : StoreClearable e.s)
    (initialized : e.s.vals.val ≠ [] ∧ e.s.envs.val ≠ [])
    (hhead : Reads (EngineRd e) .head head ch)
    (hsp : Reads (EngineRd e) .spine prefix_sp base)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (hpsGet : e.s.spines.val[prefix_sp.val]? = some ps)
    (htotalVal : total.val = ps.len.val + extra.val.length)
    (hsSliceHi : i2.val ≤ e.s.spine_args.val.length)
    (hi2Val : i2.val = ps.start.val + ps.len.val)
    (hniReady : IdIndexReady ni)
    (hvacant : ni.slots.val[slot.val]? = some 0#u32)
    (htot0 : ¬total = 0#usize)
    (hstartVal : startId.val = e.s.spine_args.val.length)
    (htotIdVal : totId.val = total.val)
    (h : (do
      let sa1 ← alloc.vec.Vec.extend_from_within alloc.alloc.Global
        nbe.V.Insts.CoreCloneClone
        (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize)
        e.s.spine_args { start := UScalar.cast .Usize ps.start, «end» := i2 }
      let sa2 ← alloc.vec.Vec.extend_from_slice nbe.V.Insts.CoreCloneClone
        sa1 extra
      let spId ← nbe.id (alloc.vec.Vec.len e.s.spines)
      let spines1 ← alloc.vec.Vec.push e.s.spines ({ start := startId, len := totId } : nbe.Spine)
      let (v', e1) ← nbe.Engine.push
        { e with s := { e.s with spines := spines1, spine_args := sa2, neus := ni } }
        (.Neutral head spId)
      let ni1 ← nbe.env_index.IdIndex.insert_at nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
        e1.s.neus slot hash v'
      ok (v', { e1 with s := { e1.s with neus := ni1 } })) = ok (v, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ReadsVal (EngineRd e') v (.neutral ch (base ++ extraCodes)) ∧
    e' = { e with s := { e.s with vals := e'.s.vals, spines := e'.s.spines,
                                  spine_args := e'.s.spine_args, neus := e'.s.neus } } ∧
    (∀ (idx : Nat) (nd : nbe.Spine), e'.s.spines.val[idx]? = some nd → nd.len = 0#u32 → e.s.spines.val[idx]? = some nd) ∧
    ((e'.s.vals = e.s.vals ∧ (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
        ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e') sp' (bvs ++ extra.val))) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ sp', e'.s.vals.val = e.s.vals.val ++ [⟨.Neutral head sp', nbe.NONE, nbe.NONE⟩] ∧
        ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e') sp' (bvs ++ extra.val))) := by
  obtain ⟨sa1, hsa1, h⟩ := bind_eq_ok h
  obtain ⟨sa2, hsa2, h⟩ := bind_eq_ok h
  obtain ⟨spId, hspId, h⟩ := bind_eq_ok h
  obtain ⟨spines1, hspines1, h⟩ := bind_eq_ok h
  obtain ⟨⟨v', e1⟩, hpush, h⟩ := bind_eq_ok h
  obtain ⟨ni1, hins, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨_, _, hsa1Val⟩ := vec_extend_from_within_v hsa1
  rw [cast_u32_usize_val, hi2Val] at hsa1Val
  have hsa2Val : sa2.val = e.s.spine_args.val ++
      ((e.s.spine_args.val.drop ps.start.val).take ps.len.val ++ extra.val) := by
    rw [vec_extend_from_slice_v hsa2, hsa1Val, List.append_assoc]
    have hdiff : ps.start.val + ps.len.val - ps.start.val = ps.len.val := by omega
    rw [hdiff]
  have hspVal : spId.val = e.s.spines.val.length := by
    simpa [alloc.vec.Vec.len] using (nbe_id_spec hspId).1
  have hspinesVal : spines1.val = e.s.spines.val ++ [⟨startId, totId⟩] :=
    vec_push_eq hspines1
  obtain ⟨hvLen, hvalsEq, he1Eq, bound, hni1Ready⟩ :=
    neutral_push_insert_step hpush hins initialized.1 rfl hniReady hvacant
  have hret : ({ e1 with s := { e1.s with neus := ni1 } } : nbe.Engine) =
      { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa2, neus := ni1 } } := by
    rw [he1Eq]
  rw [hret]
  have hext : StoreExtends (EngineRd e)
      (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa2, neus := ni1 } }) :=
    StoreExtends.of_neutral_alloc hvalsEq hspinesVal hsa2Val rfl rfl rfl rfl rfl rfl rfl
  have hslotNew : (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa2, neus := ni1 } }).slotVal v =
      some (.Neutral head spId) := by
    simp [Rd.slotVal, hvalsEq, hvLen]
  have hsliceOf : ∀ bvs, bvs.length = ps.len.val →
      (∀ (k : Nat) (hk : k < bvs.length), e.s.spine_args.val[ps.start.val + k]? = some bvs[k]) →
      (e.s.spine_args.val.drop ps.start.val).take ps.len.val = bvs := by
    intro bvs hbvLen hbaseArgs
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, hbvLen]
      rw [hi2Val] at hsSliceHi; omega
    · intro k hk1 hk2
      have h1 : ((e.s.spine_args.val.drop ps.start.val).take ps.len.val)[k]? =
          e.s.spine_args.val[ps.start.val + k]? := by
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      rw [List.getElem?_eq_getElem hk1, hbaseArgs k hk2] at h1
      exact Option.some.inj h1
  have hspGetNew : spines1.val[spId.val]? = some ⟨startId, totId⟩ := by
    rw [hspinesVal, hspVal, List.getElem?_append_right (Nat.le_refl _)]; simp
  have hspNew : Reads (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa2, neus := ni1 } })
      .spine spId (base ++ extraCodes) := by
    cases hsp with
    | @spine _ ps' bvs _ hps' hbvLen hbaseLen hbaseArgs hbaseReads =>
      rw [hpsGet] at hps'; cases hps'
      have hextraLen : extraCodes.length = extra.val.length :=
        (List.Forall₂.length_eq hextra).symm
      have hsa2Val' : sa2.val = e.s.spine_args.val ++ (bvs ++ extra.val) := by
        rw [hsa2Val, hsliceOf bvs hbvLen hbaseArgs]
      have hvsLen : (bvs ++ extra.val).length = totId.val := by
        rw [List.length_append, hbvLen, htotIdVal, htotalVal]
      have hlenMatch : (bvs ++ extra.val).length = (base ++ extraCodes).length := by
        rw [List.length_append, List.length_append, hbaseLen, hextraLen]
      refine .spine (vs := bvs ++ extra.val) hspGetNew hvsLen hlenMatch ?_ ?_
      · intro k hk
        rw [hsa2Val', hstartVal, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem hk
      · intro k hk
        by_cases hkPre : k < bvs.length
        · rw [List.getElem_append_left hkPre, List.getElem_append_left (by omega)]
          exact (hbaseReads k hkPre).mono hext
        · have hkEx : k - bvs.length < extra.val.length := by
            rw [List.length_append] at hk; omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hcodeEq : extraCodes[k - base.length]'(by omega) = extraCodes[k - bvs.length]'(by omega) := by
            congr 1; omega
          rw [hcodeEq]
          exact (List.Forall₂.getElem hextra (k - bvs.length) hkEx (by omega)).mono hext
  exact ⟨hext, { hcl with
    neus := hni1Ready
    valsBound := bound
    initialized := fun _ => ⟨by simp [hvalsEq], initialized.2⟩ }, .neutral hslotNew (hhead.mono hext) hspNew,
    rfl, spines_append_nonzero hspinesVal (by
      have hne : total.val ≠ 0 := fun hz => htot0 (UScalar.eq_of_val_eq hz)
      omega),
    .inr ⟨hvLen, spId, hvalsEq, fun bvs ⟨ps', hps', hbvLen, hbaseArgs⟩ => by
      rw [hpsGet] at hps'; cases hps'
      have hsa2Val' : sa2.val = e.s.spine_args.val ++ (bvs ++ extra.val) := by
        rw [hsa2Val, hsliceOf bvs hbvLen hbaseArgs]
      refine ⟨⟨startId, totId⟩, hspGetNew, by rw [List.length_append, hbvLen, htotIdVal, htotalVal], ?_⟩
      intro k hk
      rw [hsa2Val', hstartVal, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hk⟩⟩

private theorem neutral_apply_slice_vacant_plen0 {e e' : nbe.Engine} {head : nbe.Head} {prefix_sp : Std.U32}
    {extra : Slice nbe.V} {v : nbe.V} {ch : CHead} {base extraCodes : List CVal}
    {ps : nbe.Spine} {total : Usize} {startId totId : Std.U32}
    {ni : nbe.env_index.IdIndex nbe.V} {slot : Usize} {hash : Std.U32}
    (hcl : StoreClearable e.s)
    (initialized : e.s.vals.val ≠ [] ∧ e.s.envs.val ≠ [])
    (hhead : Reads (EngineRd e) .head head ch)
    (hsp : Reads (EngineRd e) .spine prefix_sp base)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (hpsGet : e.s.spines.val[prefix_sp.val]? = some ps)
    (htotalVal : total.val = ps.len.val + extra.val.length)
    (hniReady : IdIndexReady ni)
    (hvacant : ni.slots.val[slot.val]? = some 0#u32)
    (htot0 : ¬total = 0#usize)
    (hstartVal : startId.val = e.s.spine_args.val.length)
    (htotIdVal0 : totId.val = total.val)
    (hplen0 : ps.len.val = 0)
    (h : (do
      let sa1 ← alloc.vec.Vec.extend_from_slice nbe.V.Insts.CoreCloneClone
        e.s.spine_args extra
      let spId ← nbe.id (alloc.vec.Vec.len e.s.spines)
      let spines1 ← alloc.vec.Vec.push e.s.spines ({ start := startId, len := totId } : nbe.Spine)
      let (v', e1) ← nbe.Engine.push
        { e with s := { e.s with spines := spines1, spine_args := sa1, neus := ni } }
        (.Neutral head spId)
      let ni1 ← nbe.env_index.IdIndex.insert_at nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
        e1.s.neus slot hash v'
      ok (v', { e1 with s := { e1.s with neus := ni1 } })) = ok (v, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ReadsVal (EngineRd e') v (.neutral ch (base ++ extraCodes)) ∧
    e' = { e with s := { e.s with vals := e'.s.vals, spines := e'.s.spines,
                                  spine_args := e'.s.spine_args, neus := e'.s.neus } } ∧
    (∀ (idx : Nat) (nd : nbe.Spine), e'.s.spines.val[idx]? = some nd → nd.len = 0#u32 → e.s.spines.val[idx]? = some nd) ∧
    ((e'.s.vals = e.s.vals ∧ (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
        ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e') sp' (bvs ++ extra.val))) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ sp', e'.s.vals.val = e.s.vals.val ++ [⟨.Neutral head sp', nbe.NONE, nbe.NONE⟩] ∧
        ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e') sp' (bvs ++ extra.val))) := by
  obtain ⟨sa1, hsa1, h⟩ := bind_eq_ok h
  obtain ⟨spId, hspId, h⟩ := bind_eq_ok h
  obtain ⟨spines1, hspines1, h⟩ := bind_eq_ok h
  obtain ⟨⟨v', e1⟩, hpush, h⟩ := bind_eq_ok h
  obtain ⟨ni1, hins, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsa1Val : sa1.val = e.s.spine_args.val ++ extra.val :=
    vec_extend_from_slice_v hsa1
  have hspVal : spId.val = e.s.spines.val.length := by
    simpa [alloc.vec.Vec.len] using (nbe_id_spec hspId).1
  have htotIdVal : totId.val = extra.val.length := by
    rw [htotIdVal0, htotalVal, hplen0, Nat.zero_add]
  have hspinesVal : spines1.val = e.s.spines.val ++ [⟨startId, totId⟩] :=
    vec_push_eq hspines1
  obtain ⟨hvLen, hvalsEq, he1Eq, bound, hni1Ready⟩ :=
    neutral_push_insert_step hpush hins initialized.1 rfl hniReady hvacant
  have hret : ({ e1 with s := { e1.s with neus := ni1 } } : nbe.Engine) =
      { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } } := by
    rw [he1Eq]
  rw [hret]
  have hext : StoreExtends (EngineRd e)
      (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } }) :=
    StoreExtends.of_neutral_alloc hvalsEq hspinesVal hsa1Val rfl rfl rfl rfl rfl rfl rfl
  have hslotNew : (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } }).slotVal v =
      some (.Neutral head spId) := by
    simp [Rd.slotVal, hvalsEq, hvLen]
  have hbaseNil : base = [] := by
    cases hsp with
    | spine hps' hbvLen hbl _ _ =>
      rw [hpsGet] at hps'; cases hps'
      exact List.eq_nil_of_length_eq_zero (by omega)
  have hspGetNew : spines1.val[spId.val]? = some ⟨startId, totId⟩ := by
    rw [hspinesVal, hspVal, List.getElem?_append_right (Nat.le_refl _)]; simp
  have hspNew : Reads (EngineRd { e with s := { e.s with vals := e1.s.vals, spines := spines1, spine_args := sa1, neus := ni1 } })
      .spine spId (base ++ extraCodes) := by
    rw [hbaseNil, List.nil_append]
    have hextraLen : extraCodes.length = extra.val.length :=
      (List.Forall₂.length_eq hextra).symm
    refine .spine (vs := extra.val) hspGetNew htotIdVal.symm hextraLen.symm ?_ ?_
    · intro k hk
      rw [hsa1Val, hstartVal, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hk
    · intro k hk
      exact (List.Forall₂.getElem hextra k hk (by omega)).mono hext
  exact ⟨hext, { hcl with
    neus := hni1Ready
    valsBound := bound
    initialized := fun _ => ⟨by simp [hvalsEq], initialized.2⟩ }, .neutral hslotNew (hhead.mono hext) hspNew,
    rfl, spines_append_nonzero hspinesVal (by
      have hne : total.val ≠ 0 := fun hz => htot0 (UScalar.eq_of_val_eq hz)
      omega),
    .inr ⟨hvLen, spId, hvalsEq, fun bvs ⟨ps', hps', hbvLen, _⟩ => by
      rw [hpsGet] at hps'; cases hps'
      have hb0 : bvs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hb0, List.nil_append]
      refine ⟨⟨startId, totId⟩, hspGetNew, htotIdVal.symm, ?_⟩
      intro k hk
      rw [hsa1Val, hstartVal, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hk⟩⟩

/-- Full specification of `nbe.Engine.neutral_apply_slice` on flat spines and `NeuIndex`. -/
theorem neutral_apply_slice_spec {e e' : nbe.Engine} {head : nbe.Head} {prefix_sp : Std.U32}
    {extra : Slice nbe.V} {v : nbe.V} {ch : CHead} {base extraCodes : List CVal}
    (hcl : StoreClearable e.s)
    (hsp0 : ∃ st, e.s.spines.val[0]? = some ⟨st, 0#u32⟩)
    (hhead : Reads (EngineRd e) .head head ch)
    (hsp : Reads (EngineRd e) .spine prefix_sp base)
    (hextra : List.Forall₂ (ReadsVal (EngineRd e)) extra.val extraCodes)
    (h : nbe.Engine.neutral_apply_slice e head prefix_sp extra = ok (v, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ReadsVal (EngineRd e') v (.neutral ch (base ++ extraCodes)) ∧
    e' = { e with s := { e.s with vals := e'.s.vals, spines := e'.s.spines,
                                  spine_args := e'.s.spine_args, neus := e'.s.neus } } ∧
    (∀ (idx : Nat) (nd : nbe.Spine), e'.s.spines.val[idx]? = some nd → nd.len = 0#u32 → e.s.spines.val[idx]? = some nd) ∧
    ((e'.s.vals = e.s.vals ∧ (∃ sp', (EngineRd e).slotVal v = some (.Neutral head sp') ∧
        ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e') sp' (bvs ++ extra.val))) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ sp', e'.s.vals.val = e.s.vals.val ++ [⟨.Neutral head sp', nbe.NONE, nbe.NONE⟩] ∧
        ∀ bvs, SpineHandles (EngineRd e) prefix_sp bvs → SpineHandles (EngineRd e') sp' (bvs ++ extra.val))) := by
  have initialized := hcl.initialized (by
    obtain ⟨_, zero⟩ := hsp0
    intro empty
    simp [empty] at zero)
  unfold nbe.Engine.neutral_apply_slice at h
  by_cases hpref0 : prefix_sp = 0#u32
  · simp only [hpref0, ↓reduceIte] at h
    subst hpref0
    obtain ⟨st0, hst0⟩ := hsp0
    have hbaseNil : base = [] := by
      cases hsp with
      | spine hps' hbvLen hbl _ _ =>
        change e.s.spines.val[0]? = some _ at hps'
        rw [hst0] at hps'; cases hps'
        exact List.eq_nil_of_length_eq_zero (by change _ = 0 at hbvLen; omega)
    obtain ⟨hext, hcl', hreads, heEq, hsp0', hcases⟩ :=
      neutral_apply_head_spec hcl ⟨st0, hst0⟩ hhead hextra h
    have hbvsNil : ∀ bvs, SpineHandles (EngineRd e) 0#u32 bvs → bvs = [] := by
      intro bvs ⟨ps', hps', hbvLen, _⟩
      change e.s.spines.val[0]? = some ps' at hps'
      rw [hst0] at hps'; cases hps'
      exact List.eq_nil_of_length_eq_zero hbvLen
    refine ⟨hext, hcl', by rwa [hbaseNil, List.nil_append], heEq, hsp0', ?_⟩
    rcases hcases with ⟨hveq, sp', hslot', hspH⟩ | ⟨hvlen, sp', hvalsEq, hspH⟩
    · exact .inl ⟨hveq, sp', hslot', fun bvs hb => by rw [hbvsNil bvs hb, List.nil_append]; exact hspH⟩
    · exact .inr ⟨hvlen, sp', hvalsEq, fun bvs hb => by rw [hbvsNil bvs hb, List.nil_append]; exact hspH⟩
  · simp only [hpref0, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨ps, hpsCall, h⟩ := bind_eq_ok h
    rw [alloc.vec.Vec.index_slice_index] at hpsCall
    unfold alloc.vec.Vec.index_usize at hpsCall
    split at hpsCall
    · simp at hpsCall
    · rename_i hpsGet
      cases Result.ok_injective hpsCall
      rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hpsGet
      obtain ⟨total, totalAdd, h⟩ := bind_eq_ok h
      have htotalVal : total.val = ps.len.val + extra.val.length := by
        change total.val = ps.len.val + (Slice.len extra).val
        simpa only [cast_u32_usize_val] using uscalar_checked_add_expect_val totalAdd
      let i2 := Usize.wrapping_add (UScalar.cast .Usize ps.start) (UScalar.cast .Usize ps.len)
      obtain ⟨sSlice, hsSlice, h⟩ := bind_eq_ok h
      obtain ⟨hsSliceLo, hsSliceHi, _⟩ := vec_index_range_spec hsSlice
      have hi2Val : i2.val = ps.start.val + ps.len.val := by
        simpa only [i2, cast_u32_usize_val] using usize_wrapping_add_val_of_le
          (UScalar.cast .Usize ps.start) (UScalar.cast .Usize ps.len) hsSliceLo
      obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨probe, ni⟩, hprobe, h⟩ := bind_eq_ok h
      obtain ⟨hniReady, _, hprobeRes⟩ := id_index_probe_spec vCodec _ _ hcl.neus hprobe
      cases probe with
      | Found vf =>
        cases Result.ok_injective h
        have hpred := hprobeRes.2
        obtain ⟨hslotEx, hreads⟩ := neutral_apply_hit_reads hpsGet
          (cast_u32_usize_val ps.start) (cast_u32_usize_val ps.len)
          (by rw [htotalVal, cast_u32_usize_val]) hhead hsp hextra hpred
        have hext : StoreExtends (EngineRd e) (EngineRd { e with s := { e.s with neus := ni } }) :=
          StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact ⟨hext, { hcl with neus := hniReady }, hreads.mono hext, rfl, fun _ _ h _ => h,
          .inl ⟨rfl, let ⟨sp', h1, h2⟩ := hslotEx; ⟨sp', h1, fun bvs hb => (h2 bvs hb).mono hext⟩⟩⟩
      | Vacant slot =>
        change (if total = 0#usize then _ else _) = ok (v, e') at h
        by_cases htot0 : total = 0#usize
        · simp only [htot0, ↓reduceIte] at h
          exact neutral_apply_slice_vacant_zero hcl initialized hsp0 hhead hsp hextra
            hpsGet htotalVal hniReady hprobeRes htot0 h
        · simp only [htot0, ↓reduceIte] at h
          obtain ⟨startId, hstartId, h⟩ := bind_eq_ok h
          obtain ⟨totId, htotId, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have hstartVal : startId.val = e.s.spine_args.val.length := by
            simpa [alloc.vec.Vec.len] using (nbe_id_spec hstartId).1
          have htotIdVal : totId.val = total.val := (nbe_id_spec htotId).1
          by_cases hplenPos : (UScalar.cast .Usize ps.len) > 0#usize
          · simp only [hplenPos, ↓reduceIte] at h
            exact neutral_apply_slice_vacant_pos hcl initialized hhead hsp hextra
              hpsGet htotalVal hsSliceHi hi2Val hniReady hprobeRes htot0 hstartVal htotIdVal h
          · simp only [hplenPos, ↓reduceIte] at h
            have hplen0 : ps.len.val = 0 := by
              simp only [gt_iff_lt, UScalar.lt_equiv, cast_u32_usize_val] at hplenPos
              have h0 : (0#usize : Usize).val = 0 := rfl
              omega
            exact neutral_apply_slice_vacant_plen0 hcl initialized hhead hsp hextra
              hpsGet htotalVal hniReady hprobeRes htot0 hstartVal htotIdVal hplen0 h

/-- Specification of `nbe.Engine.neutral_proj`, constructing `CHead.proj` with an empty spine. -/
theorem neutral_proj_spec {e e' : nbe.Engine} {s : nbe.V} {n i : Std.U32} {v : nbe.V} {recv : CVal}
    (hcl : StoreClearable e.s)
    (hsp0 : ∃ st, e.s.spines.val[0]? = some ⟨st, 0#u32⟩)
    (hrecv : ReadsVal (EngineRd e) s recv)
    (h : nbe.Engine.neutral_proj e s n i = ok (v, e')) :
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ReadsVal (EngineRd e') v (.neutral (.proj n i.val recv) []) ∧
    e' = { e with s := { e.s with vals := e'.s.vals, spines := e'.s.spines,
                                  spine_args := e'.s.spine_args, neus := e'.s.neus } } ∧
    ((e'.s.vals = e.s.vals ∧ (∃ sp', (EngineRd e).slotVal v = some (.Neutral (.Proj n i s) sp') ∧
        SpineHandles (EngineRd e') sp' [])) ∨
     (v.val = e.s.vals.val.length ∧
      ∃ sp', e'.s.vals.val = e.s.vals.val ++ [⟨.Neutral (.Proj n i s) sp', nbe.NONE, nbe.NONE⟩] ∧
        SpineHandles (EngineRd e') sp' [])) := by
  unfold nbe.Engine.neutral_proj at h
  simp only [lift, bind_ok] at h
  obtain ⟨st0, hst0⟩ := hsp0
  have hspZero : Reads (EngineRd e) .spine 0#u32 [] := Reads.spine_zero hst0
  have hempty : (Array.to_slice (Std.Array.empty nbe.V)).val = [] := by
    simp [Array.to_slice, Std.Array.empty]
  have hextra : List.Forall₂ (ReadsVal (EngineRd e)) (Array.to_slice (Std.Array.empty nbe.V)).val [] := by
    rw [hempty]; exact .nil
  obtain ⟨hext, hcl', hread, heq, _, hcases⟩ := neutral_apply_slice_spec hcl ⟨st0, hst0⟩ (.proj hrecv) hspZero hextra h
  refine ⟨hext, hcl', by simpa using hread, heq, ?_⟩
  rcases hcases with ⟨hvs, sp', hslot, hspH⟩ | ⟨hlen, sp', hvs, hspH⟩
  · exact .inl ⟨hvs, sp', hslot, by simpa [hempty] using hspH [] (SpineHandles.zero hst0)⟩
  · exact .inr ⟨hlen, sp', hvs, by simpa [hempty] using hspH [] (SpineHandles.zero hst0)⟩

end Layered.Nbe
