import Layered.Terms.Abstract

/-!
# Abstracting a Range of Free Variables (`term.rs`: `abstract_range`)

`abstract_range e lo hi` replaces each free variable `i` with `lo ≤ i ≤ hi` by de Bruijn index
`depth + (hi - i)`, memoising per call on `(e, depth)`. Its raw effect is `RawTerm.absRange` on the
half-open range `[lo, hi + 1)`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- Abstraction of the free variables in `[lo, hi)` at binder depth `d`: the last one becomes the
innermost index. -/
def _root_.Leap.Refinement.Terms.RawTerm.absRange (lo hi : Nat) (d : Nat) : RawTerm → RawTerm
  | .free i => if lo ≤ i.val ∧ i.val < hi then .bound (d + (hi - 1 - i.val)) else .free i
  | .app f a => .app (f.absRange lo hi d) (a.absRange lo hi d)
  | .lam t b => .lam (t.absRange lo hi d) (b.absRange lo hi (d + 1))
  | .pi t b => .pi (t.absRange lo hi d) (b.absRange lo hi (d + 1))
  | .letE t x b => .letE (t.absRange lo hi d) (x.absRange lo hi d) (b.absRange lo hi (d + 1))
  | .proj n i s => .proj n i (s.absRange lo hi d)
  | t => t

theorem RawTerm.absRange_of_freeBound_le {lo hi : Nat} :
    ∀ {t : RawTerm} (d : Nat), t.freeBound ≤ lo → t.absRange lo hi d = t
  | .free w, _, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, ite_eq_right_iff]
    intro h'
    exfalso
    omega
  | .app f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d (by omega : f.freeBound ≤ lo),
      absRange_of_freeBound_le d (by omega : a.freeBound ≤ lo)]
  | .lam f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d (by omega : f.freeBound ≤ lo),
      absRange_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ lo)]
  | .pi f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d (by omega : f.freeBound ≤ lo),
      absRange_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ lo)]
  | .letE f x a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d (by omega : f.freeBound ≤ lo),
      absRange_of_freeBound_le d (by omega : x.freeBound ≤ lo),
      absRange_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ lo)]
  | .proj n i s, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.absRange, absRange_of_freeBound_le d h]
  | .bound _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl

theorem RawTerm.absRange_empty (lo : Nat) : ∀ (t : RawTerm) (d : Nat), t.absRange lo lo d = t
  | .free w, _ => by
    simp only [RawTerm.absRange, ite_eq_right_iff]
    intro h'
    exfalso
    omega
  | .app f a, d => by simp only [RawTerm.absRange, absRange_empty lo f d, absRange_empty lo a d]
  | .lam f a, d => by simp only [RawTerm.absRange, absRange_empty lo f d, absRange_empty lo a (d + 1)]
  | .pi f a, d => by simp only [RawTerm.absRange, absRange_empty lo f d, absRange_empty lo a (d + 1)]
  | .letE f x a, d => by
    simp only [RawTerm.absRange, absRange_empty lo f d, absRange_empty lo x d,
      absRange_empty lo a (d + 1)]
  | .proj n i s, d => by simp only [RawTerm.absRange, absRange_empty lo s d]
  | .bound _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .natLit _, _ => rfl
  | .strLit _, _ => rfl

/-- Closing the variable `m` just above a range `[lo, m)` and then abstracting the range one binder
deeper is abstracting `[lo, m + 1)`. -/
theorem RawTerm.absRange_close {lo m : Nat} {x : U32} (hx : x.val = m) (hlo : lo ≤ m) :
    ∀ (t : RawTerm) (d : Nat), (t.close x d).absRange lo m (d + 1) = t.absRange lo (m + 1) d
  | .free w, d => by
    by_cases hw : w = x
    · subst hw
      simp only [RawTerm.close, ↓reduceIte, RawTerm.absRange,
        show lo ≤ w.val ∧ w.val < m + 1 from ⟨by omega, by omega⟩]
      (try simp only [and_self, ↓reduceIte, RawTerm.bound.injEq])
      omega
    · have hwv : w.val ≠ m := fun h => hw (UScalar.eq_of_val_eq (by omega))
      by_cases hc : lo ≤ w.val ∧ w.val < m
      · simp only [RawTerm.close, hw, ↓reduceIte, RawTerm.absRange, hc,
          show lo ≤ w.val ∧ w.val < m + 1 from ⟨hc.1, by omega⟩]
        (try simp only [and_self, ↓reduceIte, RawTerm.bound.injEq])
        omega
      · simp only [RawTerm.close, hw, ↓reduceIte, RawTerm.absRange, hc,
          show ¬(lo ≤ w.val ∧ w.val < m + 1) from by omega]
  | .app f a, d => by
    simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo f d, absRange_close hx hlo a d]
  | .lam f a, d => by
    simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo f d,
      absRange_close hx hlo a (d + 1)]
  | .pi f a, d => by
    simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo f d,
      absRange_close hx hlo a (d + 1)]
  | .letE f y a, d => by
    simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo f d,
      absRange_close hx hlo y d, absRange_close hx hlo a (d + 1)]
  | .proj n i s, d => by simp only [RawTerm.close, RawTerm.absRange, absRange_close hx hlo s d]
  | .bound _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .natLit _, _ => rfl
  | .strLit _, _ => rfl

theorem node_clone (n : expr_ast.Node) : expr_ast.Node.Insts.CoreCloneClone.clone n = ok n := by
  cases n with
  | Const c us =>
    cases us <;> simp [expr_ast.Node.Insts.CoreCloneClone.clone,
      expr_ast.universe_args.UniverseArgs.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
      alloc.sync.Arc.clone, lift]
  | _ => simp [expr_ast.Node.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
      alloc.sync.Arc.clone, lift]

private theorem eq_spec_pair_u32 :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := fun k q => by
  rcases k with ⟨k1, k2⟩; rcases q with ⟨q1, q2⟩
  by_cases h1 : k1 = q1 <;> by_cases h2 : k2 = q2 <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.eq, liftFun2, core.cmp.impls.PartialEqU32.eq, h1, h2]

/-- The per-call memo map of `abstract_range`. -/
abbrev RangeMap := std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher
  alloc.alloc.Global

/-- The per-call memo of `abstract_range`: each entry abstracts its key's term. -/
def RangeCacheOK (lo hi : U32) (nodes : verified_arena.Arena expr_ast.Node)
    (cache : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global) : Prop :=
  ∀ e d r, cache.contents.lookup (e, d) = some r → ∃ raw,
    RawTermDenotes (arenaCell nodes) e raw ∧ RawTermDenotes (arenaCell nodes) r (raw.absRange lo.val (hi.val + 1) d.val)

theorem RangeCacheOK.mono {lo hi : U32} {a b : verified_arena.Arena expr_ast.Node}
    {cache : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global} (h : RangeCacheOK lo hi a cache) (hx : ArenaExtends a b) :
    RangeCacheOK lo hi b cache := fun e d r hl => by
  obtain ⟨raw, h1, h2⟩ := h e d r hl
  exact ⟨raw, h1.mono hx, h2.mono hx⟩

private theorem range_get {cache : std.collections.hash.map.HashMap (U32 × U32) U32
      rustc_hash.FxBuildHasher alloc.alloc.Global} {k : U32 × U32} {o : Option U32}
    (h : std.collections.hash.map.HashMap.get (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) cache k = ok o) :
    o = cache.contents.lookup k := by
  unfold std.collections.hash.map.HashMap.get at h
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, eq_spec_pair_u32⟩] at h
  simp only [bind_ok] at h
  rw [← Result.ok_injective h]
  rfl

private theorem range_insert {lo hi : U32} {nodes : verified_arena.Arena expr_ast.Node}
    {cache cache' : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global} {e d r : U32} {old : Option U32} {raw : RawTerm}
    (hc : RangeCacheOK lo hi nodes cache) (he : RawTermDenotes (arenaCell nodes) e raw)
    (hr : RawTermDenotes (arenaCell nodes) r (raw.absRange lo.val (hi.val + 1) d.val))
    (h : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache (e, d) r = ok (old, cache')) :
    RangeCacheOK lo hi nodes cache' := by
  intro e' d' r' hl
  unfold std.collections.hash.map.HashMap.insert at h
  rw [KernelModel.search_identity _ eq_spec_pair_u32] at h
  simp only [bind_ok] at h
  obtain ⟨m2, hm2, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hcont : cache'.contents = cache.contents.put (e, d) r := by
    unfold KernelModel.withContents at hm2
    split at hm2
    · split at hm2
      · cases Result.ok_injective hm2; rfl
      · simp at hm2
    · rename_i p hp
      have hpk : p.1 = (e, d) := by
        have := List.find?_some hp
        simpa using this
      split at hm2
      · cases Result.ok_injective hm2; simp only [hpk]
      · simp at hm2
  rw [hcont] at hl
  by_cases hk : (e', d') = (e, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    rw [KernelModel.FiniteMap.lookup_put_same] at hl
    cases hl
    exact ⟨raw, he, hr⟩
  · rw [KernelModel.FiniteMap.lookup_put_other _ _ _ _ hk] at hl
    exact hc e' d' r' hl


private theorem range_finish {lo hi : U32} {t0 t t' : term.Terms} {cache cache' : RangeMap}
    {e d r : U32} {old : Option U32} {node : expr_ast.Node} {raw0 : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hc : RangeCacheOK lo hi t.scope.nodes cache)
    (hx : ArenaExtends t0.scope.nodes t.scope.nodes)
    (hraw0 : RawTermDenotes (arenaCell t0.scope.nodes) e raw0)
    (hn : RawOfNode (arenaCell t.scope.nodes) node (raw0.absRange lo.val (hi.val + 1) d.val))
    (hnode : term.Terms.node t node = ok (r, t'))
    (hins : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache (e, d) r = ok (old, cache')) :
    StoreOK t'.u.levels t'.scope ∧ ArenaExtends t0.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RangeCacheOK lo hi t'.scope.nodes cache' ∧
      ∀ raw, RawTermDenotes (arenaCell t0.scope.nodes) e raw →
        RawTermDenotes (arenaCell t'.scope.nodes) r (raw.absRange lo.val (hi.val + 1) d.val) := by
  obtain ⟨hok', hx', hu, hr⟩ := terms_node_store_ok hok hn hnode
  have hx2 := hx.trans hx'
  refine ⟨hok', hx2, hu, range_insert (hc.mono hx') (hraw0.mono hx2) hr hins, fun raw hraw => ?_⟩
  rw [hraw.functional hraw0]
  exact hr

private theorem succ_val {d d' : U32} (h : d + 1#u32 = ok d') : d'.val = d.val + 1 := by
  have := UScalar.add_equiv d 1#u32
  rw [h] at this
  exact this.2.1

/-- `abstract_range::go` (`term.rs:283-321`): keeps the store invariant and the memo, and the
result denotes the range abstraction of its input at the current depth. -/
theorem abstract_range_go_ok (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = ok out →
      StoreOK t.u.levels t.scope → RangeCacheOK p.1 p.2 t.scope.nodes cache →
      StoreOK out.2.1.u.levels out.2.1.scope ∧ ArenaExtends t.scope.nodes out.2.1.scope.nodes ∧ out.2.1.u = t.u ∧
        RangeCacheOK p.1 p.2 out.2.1.scope.nodes out.2.2 ∧
        ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw →
          RawTermDenotes (arenaCell out.2.1.scope.nodes) out.1 (raw.absRange p.1.val (p.2.val + 1) depth.val) := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h hok hc
  obtain ⟨lo, hi⟩ := p
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hmc := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hmc
  split at h
  · rename_i hle
    cases Result.ok_injective h
    refine ⟨hok, ArenaExtends.refl _, rfl, hc, fun raw hraw => ?_⟩
    rw [RawTerm.absRange_of_freeBound_le _ (by rw [← hok.terms.free e m raw hmc hraw]; exact hle)]
    exact hraw
  · rename_i hgt
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have ho' := range_get ho
    cases o with
    | some r =>
      cases Result.ok_injective h
      refine ⟨hok, ArenaExtends.refl _, rfl, hc, fun raw hraw => ?_⟩
      obtain ⟨raw0, h1, h2⟩ := hc e depth r ho'.symm
      rw [hraw.functional h1]
      exact h2
    | none =>
      obtain ⟨n, hn, h⟩ := bind_eq_ok h
      have hcell := arena_index_cell hok.terms.nodesWF hn
      rw [cast_usize_val] at hcell
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      rw [node_clone] at hn1
      cases Result.ok_injective hn1
      have hlt : e.val < arenaLen t.scope.nodes := arenaCell_some_lt hok.terms.nodesWF hcell
      obtain ⟨raw0, hraw0⟩ := hok.terms.decodes e hlt
      have hfb : lo.val < raw0.freeBound := by
        rw [← hok.terms.free e m raw0 hmc hraw0]
        exact Nat.lt_of_not_le hgt
      cases n with
      | Free i2 =>
        have hr0 : raw0 = .free i2 := raw_inv hcell hraw0
        subst hr0
        have hlo : lo.val ≤ i2.val := by simp only [RawTerm.freeBound] at hfb; omega
        dsimp only at h
        split at h
        · rename_i hle2
          have hle2' : i2.val ≤ hi.val := hle2
          obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
          obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
          obtain ⟨⟨r, t1⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨⟨old, cache1⟩, hins, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hv3 : i3.val = hi.val - i2.val := by
            have := UScalar.sub_equiv hi i2
            rw [hi3] at this
            obtain ⟨_, h2, _⟩ := this
            omega
          have hv4 : i4.val = depth.val + i3.val := by
            have := UScalar.add_equiv depth i3
            rw [hi4] at this
            exact this.2.1
          have hnr : RawOfNode (arenaCell t.scope.nodes) (.Bound i4)
              ((RawTerm.free i2).absRange lo.val (hi.val + 1) depth.val) := by
            simp only [RawOfNode, RawTerm.absRange,
              show lo.val ≤ i2.val ∧ i2.val < hi.val + 1 from ⟨hlo, by omega⟩]
            (try simp only [and_self, ↓reduceIte, RawTerm.bound.injEq])
            omega
          exact range_finish hok hc (ArenaExtends.refl _) hraw0 hnr hnode hins
        · rename_i hgt2
          have hgt2' : ¬ i2.val ≤ hi.val := hgt2
          cases Result.ok_injective h
          refine ⟨hok, ArenaExtends.refl _, rfl, hc, fun raw hraw => ?_⟩
          rw [hraw.functional hraw0]
          simp only [RawTerm.absRange,
            show ¬(lo.val ≤ i2.val ∧ i2.val < hi.val + 1) from by omega, ↓reduceIte]
          exact hraw0
      | App a b =>
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨⟨i3, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨hok2, hx2, hu2, hc2, hr2⟩ := ih _ _ _ _ _ h2 hok1 hc1
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache3⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
        obtain ⟨hok3, hx3, hu3, hc3, hr3⟩ := range_finish (node := .App i2 i3) (d := depth) hok2 hc2 (hx1.trans hx2) hraw0
          ⟨_, _, rfl, (hr1 ra ha).mono hx2, hr2 rb (hb.mono hx1)⟩ hnode hins
        exact ⟨hok3, hx3, hu3.trans (hu2.trans hu1), hc3, hr3⟩
      | Lam a b =>
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        obtain ⟨⟨i4, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨hok2, hx2, hu2, hc2, hr2⟩ := ih _ _ _ _ _ h2 hok1 hc1
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache3⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
        have hb' := hr2 rb (hb.mono hx1)
        rw [succ_val hi3] at hb'
        obtain ⟨hok3, hx3, hu3, hc3, hr3⟩ := range_finish (node := .Lam i2 i4) (d := depth) hok2 hc2 (hx1.trans hx2) hraw0
          ⟨_, _, rfl, (hr1 ra ha).mono hx2, hb'⟩ hnode hins
        exact ⟨hok3, hx3, hu3.trans (hu2.trans hu1), hc3, hr3⟩
      | Pi a b =>
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        obtain ⟨⟨i4, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨hok2, hx2, hu2, hc2, hr2⟩ := ih _ _ _ _ _ h2 hok1 hc1
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache3⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
        have hb' := hr2 rb (hb.mono hx1)
        rw [succ_val hi3] at hb'
        obtain ⟨hok3, hx3, hu3, hc3, hr3⟩ := range_finish (node := .Pi i2 i4) (d := depth) hok2 hc2 (hx1.trans hx2) hraw0
          ⟨_, _, rfl, (hr1 ra ha).mono hx2, hb'⟩ hnode hins
        exact ⟨hok3, hx3, hu3.trans (hu2.trans hu1), hc3, hr3⟩
      | Let a v b =>
        obtain ⟨⟨i2, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨⟨i3, t2, cache2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨hok2, hx2, hu2, hc2, hr2⟩ := ih _ _ _ _ _ h2 hok1 hc1
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        obtain ⟨⟨i5, t3, cache3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨hok3, hx3, hu3, hc3, hr3⟩ := ih _ _ _ _ _ h3 hok2 hc2
        obtain ⟨⟨r, t4⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache4⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := raw_inv hcell hraw0
        have hb' := hr3 rb ((hb.mono hx1).mono hx2)
        rw [succ_val hi4] at hb'
        obtain ⟨hok4, hx4, hu4, hc4, hr4⟩ := range_finish (node := .Let i2 i3 i5) (d := depth) hok3 hc3 ((hx1.trans hx2).trans hx3) hraw0
          ⟨_, _, _, rfl, ((hr1 ra ha).mono hx2).mono hx3, (hr2 rv (hv.mono hx1)).mono hx3, hb'⟩
          hnode hins
        exact ⟨hok4, hx4, hu4.trans (hu3.trans (hu2.trans hu1)), hc4, hr4⟩
      | Proj pn pi a =>
        obtain ⟨⟨i3, t1, cache1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hok1, hx1, hu1, hc1, hr1⟩ := ih _ _ _ _ _ h1 hok hc
        obtain ⟨⟨r, t2⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache2⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨ra, rfl, ha⟩ := raw_inv hcell hraw0
        obtain ⟨hok2, hx2, hu2, hc2, hr2⟩ := range_finish (node := .Proj pn pi i3) (d := depth) hok1 hc1 hx1 hraw0
          ⟨_, rfl, hr1 ra ha⟩ hnode hins
        exact ⟨hok2, hx2, hu2.trans hu1, hc2, hr2⟩
      | _ =>
        cases Result.ok_injective h
        refine ⟨hok, ArenaExtends.refl _, rfl, hc, fun raw hraw => ?_⟩
        rw [hraw.functional hraw0]
        have := raw_inv hcell hraw0
        simp only [RawOfNode] at this
        subst this
        exact hraw0

/-- `Terms::abstract_range` (`term.rs:282-323`). -/
theorem abstract_range_ok {t t' : term.Terms} {e lo hi r : U32} (hok : StoreOK t.u.levels t.scope)
    (h : term.Terms.abstract_range t e lo hi = ok (r, t')) :
    StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw →
        RawTermDenotes (arenaCell t'.scope.nodes) r (raw.absRange lo.val (hi.val + 1) 0) := by
  unfold term.Terms.abstract_range at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, t1, c⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hc : RangeCacheOK lo hi t.scope.nodes hm := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    intro e' d' r' hl
    simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl
  obtain ⟨hok', hx, hu, _, hr⟩ := abstract_range_go_ok (lo, hi) t e 0#u32 hm _ hgo hok hc
  exact ⟨hok', hx, hu, hr⟩

#print axioms abstract_range_ok

end Layered.Terms
