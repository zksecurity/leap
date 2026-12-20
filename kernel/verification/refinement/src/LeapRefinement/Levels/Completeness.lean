module

public import LeapRefinement.Levels.Store
import all LeapRefinement.Levels.Compare

/-!
# Semantic completeness of normal universe comparison returns

The arena order and zero cell bound successor offsets. Distinct polynomial keys
and branch choices keep the two vector guards below the target width. These
conditions exclude option refusals on normal return without assuming termination.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Metalean Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Leap.Refinement.Levels

variable {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
  {ps : List U32} {hnodup : ps.Nodup} {a b : U32} {u v : Level ps.length}

/-- Restrict an arbitrary handle assignment to the parameters of a reading. -/
theorem UnivDenotes.restrict (h : UnivDenotes (arenaCell source) ps hnodup a u)
    (σ : U32 → Nat) : ValueReads source σ a (u.eval fun i => σ ps[i]) := by
  obtain ⟨r, hr, rfl⟩ := h
  change ValueReads source σ a (r.eval fun i => σ ps[i])
  induction hr with
  | zero hi => exact .zero hi
  | param hi hp => simp only [RawLevel.eval_param, hp]; exact .param hi
  | succ hi _ ih => exact .succ hi ih
  | max hi _ _ ih₁ ih₂ => exact .max hi ih₁ ih₂
  | imax hi _ _ ih₁ ih₂ =>
    simpa only [RawLevel.eval_imax, Nat.imax] using ValueReads.imax hi ih₁ ih₂

theorem compareValid_of_le (hu : UnivDenotes (arenaCell source) ps hnodup a u)
    (hv : UnivDenotes (arenaCell source) ps hnodup b v) (hle : u ≤ v)
    (cs : List (U32 × Bool)) : CompareValid source a b cs := by
  intro ρ n m hn hm
  rw [hn.functional (UnivDenotes.restrict hu _), hm.functional (UnivDenotes.restrict hv _)]
  exact hle _

/-- A residual valuation at either child gives a valuation at its parent. -/
theorem assignment_lift {cs p} (hp : decision cs p = none) (bit : Bool) (ψ : U32 → Nat) :
    ∃ ρ, assignment cs ρ = assignment (cs ++ [(p, bit)]) ψ := by
  refine ⟨fun q => if p = q then (if bit then ψ p + 1 else 0) else ψ q, ?_⟩
  funext q
  by_cases h : p = q
  · subst q; cases bit <;> simp [assignment, decision_append, decision, hp]
  · simp [assignment, decision_append, decision, h, Option.or_none]

private theorem distinct_length {α : Type} {xs : List α} (hd : xs.Nodup)
    (code : α → Nat) (hinj : Function.Injective code) (n : Nat)
    (hlt : ∀ a, code a < n) : xs.length ≤ n := by
  have hs : xs.map code ⊆ List.range n := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (hlt x)
  simpa using (hd.map hinj).length_le_of_subset hs

private theorem handle_bound (p : U32) : p.val < 2 ^ 32 := by scalar_tac

private theorem choices_length {cs : List (U32 × Bool)} (hd : (cs.map Prod.fst).Nodup) :
    cs.length ≤ 2 ^ 32 := by
  simpa using distinct_length hd UScalar.val (fun _ _ => UScalar.eq_of_val_eq)
    _ handle_bound

private theorem poly_length {xs : List Mono} (hd : (xs.map Prod.fst).Nodup) :
    xs.length ≤ 2 ^ 32 + 1 := by
  let code : Option U32 → Nat := fun k => k.elim 0 (fun p => p.val + 1)
  have hi : Function.Injective code := by
    intro x y he
    cases x <;> cases y <;> simp [code] at *
    exact UScalar.eq_of_val_eq he
  have hb : ∀ x, code x < 2 ^ 32 + 1 := by
    rintro (_ | p)
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (handle_bound p)
  simpa using distinct_length hd code hi _ hb

private theorem decision_absent {cs : List (U32 × Bool)} {p : U32}
    (hp : decision cs p = none) : p ∉ cs.map Prod.fst := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, b⟩ := x
    by_cases h : q = p
    · simp [decision, h] at hp
    · simp [decision, h] at hp
      simp [Ne.symm h, ih hp]

theorem extend_complete {cs : Slice (U32 × Bool)} {p bit out}
    (hw : 2 ^ 32 + 1 < Usize.max) (hd : (cs.val.map Prod.fst).Nodup)
    (hp : decision cs.val p = none)
    (h : Kernel.verified_universe.extend cs p bit = ok out) :
    ∃ ys, out = some ys ∧ (ys.val.map Prod.fst).Nodup := by
  cases out with
  | none =>
    unfold Kernel.verified_universe.extend at h
    dsimp only at h
    split at h
    · next he =>
      have he' : cs.val.length = Usize.max := by simpa [core.num.Usize.MAX] using congrArg UScalar.val he
      have := choices_length hd
      omega
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
  | some ys =>
    refine ⟨ys, rfl, ?_⟩
    rw [extend_spec h, List.map_append, List.nodup_append]
    refine ⟨hd, by simp, ?_⟩
    intro x hx y hy he
    have hy' : y = p := List.mem_singleton.mp hy
    exact decision_absent hp ((he.trans hy') ▸ hx)

theorem find_key_miss (poly : Slice Mono) (key : Option U32) :
    ∀ i, Kernel.verified_universe.find_key_loop poly key i = ok none →
      key ∉ (poly.val.drop i.val).map Prod.fst := by
  partial_induct Kernel.verified_universe.find_key_loop
  intro f ih i h
  dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, hx, h⟩ := bind_eq_ok h
    simp only [option_eq_u32, lift, bind_ok, decide_eq_true_eq] at h
    change (if k = key then ok (some i) else f (Usize.wrapping_add i 1#usize)) = ok none at h
    split at h
    · simp at h
    · next hne =>
      have hget := slice_index_val hx
      have hs := Models.usize_wrapping_succ_val i
        (List.getElem?_eq_some_iff.mp hget).1 (Slice.length_ineq poly)
      have hi := ih _ h
      rw [hs] at hi
      rw [drop_of_get hget]
      simp only [List.map_cons, List.mem_cons, Ne.symm hne, hi, or_self, not_false_eq_true]
  · have hb : poly.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hb]

private theorem keep_keys {xs : List Mono} {i : Nat} {m entry : Mono}
    (hi : xs[i]? = some m) (hk : m.1 = entry.1) :
    (xs.set i entry).map Prod.fst = xs.map Prod.fst := by
  rw [List.map_set, ← hk]
  apply List.ext_getElem?
  intro j
  by_cases h : i = j
  · subst j
    have hb := (List.getElem?_eq_some_iff.mp hi).1
    simp [hb, (List.getElem?_eq_some_iff.mp hi).2]
  · simp [h]

theorem insert_complete {poly : alloc.vec.Vec Mono} {entry : Mono} {o out}
    (hw : 2 ^ 32 + 1 < Usize.max) (hd : (poly.val.map Prod.fst).Nodup)
    (h : Kernel.verified_universe.insert poly entry = ok (o, out)) :
    o = some () ∧ (out.val.map Prod.fst).Nodup := by
  unfold Kernel.verified_universe.insert at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  cases found with
  | none =>
    dsimp +zeta +iota +proj +zetaDelta only at h
    split at h
    · next he =>
      have he' : poly.val.length = Usize.max := by simpa [core.num.Usize.MAX] using congrArg UScalar.val he
      have := poly_length hd
      omega
    · obtain ⟨out', hp, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rw [vec_push_val hp, List.map_append, List.nodup_append]
      have hmiss : entry.1 ∉ poly.val.map Prod.fst := by
        simpa [alloc.vec.Vec.deref] using find_key_miss _ _ _ hf
      refine ⟨rfl, hd, by simp, ?_⟩
      intro x hx y hy he
      have hy' : y = entry.1 := List.mem_singleton.mp hy
      exact hmiss ((he.trans hy') ▸ hx)
  | some i =>
    obtain ⟨old, hi, hk⟩ := find_key_loop_spec _ _ _ _ hf
    obtain ⟨⟨k, v⟩, hx, h⟩ := bind_eq_ok h
    have hx' := vec_index_val hx
    have hi : poly.val[i.val]? = some old := by simpa [alloc.vec.Vec.deref] using hi
    have he : old = (k, v) := Option.some.inj (hi.symm.trans hx')
    subst old
    have hk : k = entry.1 := hk
    change (if v < entry.2 then do
      let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Mono) poly i
      ok (some (), back entry)
      else ok (some (), poly)) = ok (o, out) at h
    split at h
    · simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
      obtain ⟨⟨_, back⟩, hm, h⟩ := bind_eq_ok h
      obtain ⟨x, _, hm⟩ := bind_eq_ok hm
      cases Result.ok_injective hm
      cases Result.ok_injective h
      simp only [alloc.vec.Vec.set_val_eq]
      rw [keep_keys hi hk]
      exact ⟨trivial, hd⟩
    · cases Result.ok_injective h
      exact ⟨rfl, hd⟩

theorem merge_complete (hw : 2 ^ 32 + 1 < Usize.max) (rhs : Slice Mono) :
    ∀ lhs i o out, Kernel.verified_universe.merge_loop rhs lhs i = ok (o, out) →
      (lhs.val.map Prod.fst).Nodup → o = some () ∧ (out.val.map Prod.fst).Nodup := by
  partial_induct Kernel.verified_universe.merge_loop
  intro f ih lhs i o out h hd
  dsimp only at h
  split at h
  · obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨⟨opt, lhs'⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨rfl, hd'⟩ := insert_complete hw hd hp
    simp only [lift, bind_ok] at h
    exact ih lhs' _ o out h hd'
  · cases Result.ok_injective h
    exact ⟨rfl, hd⟩

theorem increment_complete :
    ∀ poly i o out, Kernel.verified_universe.increment_loop poly i = ok (o, out) →
      (∀ j m, i.val ≤ j → poly.val[j]? = some m → m.2.val < U32.max) → o = some () := by
  partial_induct Kernel.verified_universe.increment_loop
  intro f ih poly i o out h hb
  dsimp only at h
  split at h
  · obtain ⟨⟨key, offset⟩, hx, h⟩ := bind_eq_ok h
    simp only [hx, lift, bind_ok] at h
    have hx' := slice_index_val hx
    have hoff : offset.val < U32.max := hb _ _ le_rfl hx'
    have hsum : offset.val + (1#u32).val ≤ UScalar.max .U32 := by scalar_tac
    have hs := UScalar.add_spec hsum
    obtain ⟨val, he⟩ : ∃ v, offset + 1#u32 = ok v := by
      cases he : offset + 1#u32 using Result.cases with
      | ret a => exact ⟨a, rfl⟩
      | vis i k => rw [he] at hs; exact ((WP.spec_vis i k).mp hs).elim
      | div => rw [he] at hs; exact (WP.spec_div.mp hs).elim
    have hc : U32.checked_add offset 1#u32 = some val := by
      unfold U32.checked_add core.num.checked_add_UScalar Option.ofResult
      rw [he]; rfl
    change (do
      match U32.checked_add offset 1#u32 with
      | some val => do
        let s ← Slice.update poly i (key, val)
        f s (Usize.wrapping_add i 1#usize)
      | none => ok (none, poly)) = ok (o, out) at h
    rw [hc] at h
    obtain ⟨s, hu, h⟩ := bind_eq_ok h
    have hu' : s.val = poly.val.set i.val (key, val) := by
      unfold Slice.update at hu
      rw [hx'] at hu
      cases Result.ok_injective hu
      simp
    apply ih _ _ _ _ h
    intro j m hj hm
    rw [Models.usize_wrapping_succ_val i
      (List.getElem?_eq_some_iff.mp hx').1 (Slice.length_ineq poly)] at hj
    apply hb _ _ (by omega : i.val ≤ j)
    simpa [hu', show i.val ≠ j by omega] using hm
  · cases Result.ok_injective h
    rfl

structure BoundedPoly (id : U32) (xs : List Mono) : Prop where
  keys : (xs.map Prod.fst).Nodup
  offsets : ∀ m ∈ xs, m.2.val ≤ id.val

theorem BoundedPoly.increment {poly out : Slice Mono} {i j : U32} {o}
    (hb : BoundedPoly i poly.val) (hlt : i.val < j.val)
    (h : Kernel.verified_universe.increment poly = ok (o, out)) :
    o = some () ∧ BoundedPoly j out.val := by
  have ho := increment_complete poly 0#usize o out h (by
    intro k m _ hm
    have he := hb.offsets m (List.mem_of_getElem? hm)
    have hj : j.val ≤ U32.max := by scalar_tac
    omega)
  subst o
  have hi := increment_loop_spec poly 0#usize out h
  have hr : List.Forall₂ (fun a b : Mono => b.1 = a.1 ∧ b.2.val = a.2.val + 1)
      poly.val out.val := by
    apply List.forall₂_of_length_eq_of_get hi.1.symm
    intro k h₁ h₂
    obtain ⟨n, hn, hk, hv⟩ := hi.2 k poly.val[k] (List.getElem?_eq_getElem h₁)
    have he : n = out.val[k] := by simpa [List.getElem?_eq_getElem h₂] using hn.symm
    subst n
    exact ⟨hk, by simpa using hv⟩
  refine ⟨rfl, ?_, ?_⟩
  · have he : out.val.map Prod.fst = poly.val.map Prod.fst := by
      generalize poly.val = xs, out.val = ys at hr ⊢
      clear * - hr
      induction hr with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, h.1, ih]
    exact he.symm ▸ hb.keys
  · intro m hm
    obtain ⟨x, hx, _, he⟩ := List.Forall₂.mem_right hr _ hm
    have := hb.offsets x hx
    omega

theorem BoundedPoly.merge {lhs rhs out : alloc.vec.Vec Mono} {i j k : U32} {o}
    (hw : 2 ^ 32 + 1 < Usize.max) (hl : BoundedPoly i lhs.val) (hr : BoundedPoly j rhs.val)
    (hlt : i.val < k.val) (hrt : j.val < k.val)
    (h : Kernel.verified_universe.merge lhs (alloc.vec.Vec.deref rhs) = ok (o, out)) :
    o = some () ∧ BoundedPoly k out.val := by
  obtain ⟨rfl, hd⟩ := merge_complete hw _ _ 0#usize _ _ h hl.keys
  refine ⟨rfl, hd, ?_⟩
  intro m hm
  rcases (merge_loop_spec _ _ 0#usize _ h).1 m hm with hx | hx
  · exact (hl.offsets m hx).trans hlt.le
  · exact (hr.offsets m (by simpa [alloc.vec.Vec.deref] using hx)).trans hrt.le

def NormalBound (id : U32) : Option (core.result.Result (alloc.vec.Vec Mono) U32) → Prop
  | none => False
  | some (.Err _) => True
  | some (.Ok poly) => BoundedPoly id poly.val

theorem normalize_complete (hw : 2 ^ 32 + 1 < Usize.max) (he : LevelArenaEarlier source)
    (hz : arenaCell source 0 = some .Zero) (cs : Slice (U32 × Bool))
    {r : RawLevel ps.length} (hr : RawUnivDenotes (arenaCell source) ps hnodup a r)
    {out} (h : Kernel.verified_universe.normalize source a cs = ok out) :
    NormalBound a out := by
  induction hr generalizing out with
  | zero hi =>
    rw [Kernel.verified_universe.normalize.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    cases Result.ok_injective h
    constructor <;> simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val]
  | @param l p i hi hp =>
    have hl : 0 < l.val := by
      by_contra! hle
      rw [Nat.eq_zero_of_le_zero hle, hz] at hi
      cases hi
    rw [Kernel.verified_universe.normalize.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    obtain ⟨d, _, h⟩ := bind_eq_ok h
    rcases d with _ | (_ | _) <;> dsimp only [Bool.false_eq_true, ↓reduceIte] at h
    all_goals
      obtain ⟨poly, hp, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hp' := vec_push_val hp
      simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hp'
      constructor <;> simp [hp']
    omega
  | @succ l child _ hi _ ih =>
    have ht : child.val < l.val := he _ _ hi
    rw [Kernel.verified_universe.normalize.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h
    · scalar_tac
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hb := ih hr
    cases r with
    | none => exact False.elim hb
    | some r =>
      cases r with
      | Err p => cases Result.ok_injective h; trivial
      | Ok poly =>
        obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
        obtain ⟨rfl, hb'⟩ := BoundedPoly.increment (poly := poly.slice)
          (i := child) (j := l) hb ht hs
        cases Result.ok_injective h
        exact hb'
  | @max l a b _ _ hi _ _ iha ihb =>
    have ht : a.val < l.val ∧ b.val < l.val := he _ _ hi
    rw [Kernel.verified_universe.normalize.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h
    · scalar_tac
    split at h
    · scalar_tac
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hl := iha hr
    rcases r with _ | (left | p)
    · exact False.elim hl
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      have hr' := ihb hr
      rcases r with _ | (right | p)
      · exact False.elim hr'
      · obtain ⟨⟨o, result⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨rfl, hb⟩ := BoundedPoly.merge hw (i := a) (j := b) (k := l) hl hr' ht.1 ht.2 hm
        cases Result.ok_injective h
        exact hb
      · cases Result.ok_injective h; trivial
    · cases Result.ok_injective h; trivial
  | @imax l a b _ _ hi _ _ iha ihb =>
    have ht : a.val < l.val ∧ b.val < l.val := he _ _ hi
    rw [Kernel.verified_universe.normalize.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h
    · scalar_tac
    split at h
    · scalar_tac
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hr' := ihb hr
    rcases r with _ | (right | p)
    · exact False.elim hr'
    · obtain ⟨c, _, h⟩ := bind_eq_ok h
      cases c with
      | Variable p => cases Result.ok_injective h; trivial
      | Zero =>
        simp only at h
        cases Result.ok_injective h
        constructor <;> simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val]
      | Positive =>
        obtain ⟨r, hr, h⟩ := bind_eq_ok h
        have hl := iha hr
        rcases r with _ | (left | p)
        · exact False.elim hl
        · obtain ⟨⟨o, result⟩, hm, h⟩ := bind_eq_ok h
          obtain ⟨rfl, hb⟩ := BoundedPoly.merge hw (i := a) (j := b) (k := l) hl hr' ht.1 ht.2 hm
          cases Result.ok_injective h
          exact hb
        · cases Result.ok_injective h; trivial
    · cases Result.ok_injective h; trivial

theorem CompareValid.child {cs p bit} (hc : CompareValid source a b cs)
    (hp : decision cs p = none) : CompareValid source a b (cs ++ [(p, bit)]) := by
  intro ψ n m hn hm
  obtain ⟨ρ, he⟩ := assignment_lift hp bit ψ
  exact hc ρ n m (he.symm ▸ hn) (he.symm ▸ hm)

private theorem compare_split_complete {cs : Slice (U32 × Bool)} {p answer}
    (hw : 2 ^ 32 + 1 < Usize.max)
    (f : Slice (U32 × Bool) → Result Bool)
    (ih : ∀ cs ans, f cs = ok ans → (cs.val.map Prod.fst).Nodup →
      CompareValid source a b cs.val → ans = true)
    (hd : (cs.val.map Prod.fst).Nodup) (hc : CompareValid source a b cs.val)
    (hp : decision cs.val p = none)
    (h : (do
      let z ← Kernel.verified_universe.extend cs p false
      match z with
      | none => ok false
      | some zero => do
        let r ← f (alloc.vec.Vec.deref zero)
        if r then do
          let s ← Kernel.verified_universe.extend cs p true
          match s with
          | none => ok false
          | some pos => f (alloc.vec.Vec.deref pos)
        else ok false) = ok answer) : answer = true := by
  obtain ⟨zero, hz, h⟩ := bind_eq_ok h
  obtain ⟨zs, rfl, hdz⟩ := extend_complete hw hd hp hz
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hc₀ : CompareValid source a b zs.val := by rw [extend_spec hz]; exact hc.child hp
  have htrue := ih _ _ hr (by simpa [alloc.vec.Vec.deref] using hdz)
    (by simpa [alloc.vec.Vec.deref] using hc₀)
  subst r
  obtain ⟨pos, hs, h⟩ := bind_eq_ok h
  obtain ⟨ys, rfl, hdy⟩ := extend_complete hw hd hp hs
  have hc₁ : CompareValid source a b ys.val := by rw [extend_spec hs]; exact hc.child hp
  exact ih (alloc.vec.Vec.deref ys) _ h (by simpa [alloc.vec.Vec.deref] using hdy)
    (by simpa [alloc.vec.Vec.deref] using hc₁)

theorem compare_complete (hw : 2 ^ 32 + 1 < Usize.max) (he : LevelArenaEarlier source)
    (hz : arenaCell source 0 = some .Zero)
    (hu : UnivDenotes (arenaCell source) ps hnodup a u)
    (hv : UnivDenotes (arenaCell source) ps hnodup b v) :
    ∀ cs ans, Kernel.verified_universe.compare source a b cs = ok ans →
      (cs.val.map Prod.fst).Nodup → CompareValid source a b cs.val → ans = true := by
  have huread := UnivDenotes.restrict hu
  have hvread := UnivDenotes.restrict hv
  obtain ⟨ra, ha, rfl⟩ := hu
  obtain ⟨rb, hb, rfl⟩ := hv
  partial_induct Kernel.verified_universe.compare
  intro f ih cs ans h hd hc
  dsimp only at h
  split at h
  · exact (Result.ok_injective h).symm
  obtain ⟨left, hl, h⟩ := bind_eq_ok h
  have hl' := normalize_spec source cs a left hl
  have hbl := normalize_complete hw he hz cs ha hl
  cases left with
  | none => exact False.elim hbl
  | some left =>
    obtain ⟨right, hr, h⟩ := bind_eq_ok h
    have hr' := normalize_spec source cs b right hr
    have hbr := normalize_complete hw he hz cs hb hr
    cases right with
    | none => exact False.elim hbr
    | some right =>
      cases left with
      | Err p =>
        simp only [bind_ok] at h
        exact compare_split_complete hw f ih hd hc (p := p) hl' h
      | Ok lhs =>
        cases right with
        | Err p =>
          simp only [bind_ok] at h
          exact compare_split_complete hw f ih hd hc (p := p) hr' h
        | Ok rhs =>
          simp only [Aeneas.Std.bind_assoc, bind_ok] at h
          obtain ⟨answer, hp, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          apply (polynomial_le_complete hr'.1 hp).mpr
          intro ρ
          have hn := huread (assignment cs.val ρ)
          have hm := hvread (assignment cs.val ρ)
          rw [hl'.2.2 ρ _ hn, hr'.2.2 ρ _ hm]
          exact hc ρ _ _ hn hm

/-- On normal return, the extracted inequality test decides semantic level order. -/
theorem less_or_equal_iff {answer : Bool}
    (hw : 2 ^ 32 + 1 < Usize.max) (he : LevelArenaEarlier source)
    (hz : arenaCell source 0 = some .Zero)
    (hu : UnivDenotes (arenaCell source) ps hnodup a u)
    (hv : UnivDenotes (arenaCell source) ps hnodup b v)
    (h : Kernel.verified_universe.less_or_equal source a b = ok answer) :
    answer = true ↔ u ≤ v := by
  constructor
  · rintro rfl
    exact less_or_equal_sound hu hv h
  · intro hle
    exact compare_complete hw he hz hu hv _ _ h
      (by simp [alloc.vec.Vec.deref]) (compareValid_of_le hu hv hle _)

/-- Both directions of comparison use the same arena and parameter list. -/
theorem equivalent_iff {answer : Bool}
    (hw : 2 ^ 32 + 1 < Usize.max) (he : LevelArenaEarlier source)
    (hz : arenaCell source 0 = some .Zero)
    (hu : UnivDenotes (arenaCell source) ps hnodup a u)
    (hv : UnivDenotes (arenaCell source) ps hnodup b v)
    (h : Kernel.verified_universe.equivalent source a b = ok answer) :
    answer = true ↔ u = v := by
  constructor
  · rintro rfl
    exact equivalent_sound hu hv h
  · rintro rfl
    unfold Kernel.verified_universe.equivalent at h
    obtain ⟨le, hl, h⟩ := bind_eq_ok h
    have := (less_or_equal_iff hw he hz hu hv hl).mpr le_rfl
    subst le
    exact (less_or_equal_iff hw he hz hv hu h).mpr le_rfl

/-- Semantic equality at the term-store entry point, conditional on a normal return. -/
theorem terms_level_eq_iff {t : Kernel.term.Terms} {answer : Bool}
    (hw : 2 ^ 32 + 1 < Usize.max) (he : LevelArenaEarlier t.u.levels)
    (hz : arenaCell t.u.levels 0 = some .Zero)
    (hu : UnivDenotes (arenaCell t.u.levels) ps hnodup a u)
    (hv : UnivDenotes (arenaCell t.u.levels) ps hnodup b v)
    (h : Kernel.universe.Terms.level_eq t a b = ok answer) :
    answer = true ↔ u = v :=
  equivalent_iff hw he hz hu hv h

end Leap.Refinement.Levels
