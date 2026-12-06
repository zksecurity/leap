import Layered.Terms.Build

/-!
# Term Builders (`term.rs`: `app`, `apps`, `constant`, and nodes from decoded children)

A node built over children that decode to raw terms decodes to the corresponding raw term in the
grown arena. `apps` folds applications left to right; `constant` copies its universe arguments.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

theorem RawOfNode.mono {a b : verified_arena.Arena expr_ast.Node} {n : expr_ast.Node} {r : RawTerm}
    (he : ArenaExtends a b) (h : RawOfNode (arenaCell a) n r) : RawOfNode (arenaCell b) n r := by
  cases n <;> simp only [RawOfNode] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨rx, ry, rfl, hx, hy⟩ := h; exact ⟨rx, ry, rfl, hx.mono he, hy.mono he⟩)
    | (obtain ⟨rx, ry, rz, rfl, hx, hy, hz⟩ := h; exact ⟨rx, ry, rz, rfl, hx.mono he, hy.mono he, hz.mono he⟩)
    | (obtain ⟨rx, rfl, hx⟩ := h; exact ⟨rx, rfl, hx.mono he⟩)

/-- A cell found for node `n` decodes to whatever `n` decodes to one constructor deep. -/
theorem found_raw {nodes : verified_arena.Arena expr_ast.Node} {n : expr_ast.Node} {i : U32}
    {r : RawTerm} (hf : Found nodes n i) (hr : RawOfNode (arenaCell nodes) n r) :
    RawTermDenotes (arenaCell nodes) i r := by
  obtain ⟨old, hcell, hs⟩ := hf
  cases n <;> cases old <;> simp only [NodeSame] at hs <;> simp only [RawOfNode] at hr
  case Bound.Bound => subst hr; subst hs; exact .bound hcell
  case Free.Free => subst hr; subst hs; exact .free hcell
  case Sort.Sort => subst hr; subst hs; exact .sort hcell
  case Const.Const =>
    obtain ⟨rfl, hus⟩ := hs; subst hr; rw [← hus]; exact .const hcell
  case App.App =>
    obtain ⟨rx, ry, rfl, hx, hy⟩ := hr; obtain ⟨rfl, rfl⟩ := hs; exact .app hcell hx hy
  case Lam.Lam =>
    obtain ⟨rx, ry, rfl, hx, hy⟩ := hr; obtain ⟨rfl, rfl⟩ := hs; exact .lam hcell hx hy
  case Pi.Pi =>
    obtain ⟨rx, ry, rfl, hx, hy⟩ := hr; obtain ⟨rfl, rfl⟩ := hs; exact .pi hcell hx hy
  case Let.Let =>
    obtain ⟨rx, ry, rz, rfl, hx, hy, hz⟩ := hr; obtain ⟨rfl, rfl, rfl⟩ := hs
    exact .letE hcell hx hy hz
  case Proj.Proj =>
    obtain ⟨rx, rfl, hx⟩ := hr; obtain ⟨rfl, rfl, rfl⟩ := hs; exact .proj hcell hx
  case Nat.Nat => subst hr; rw [← hs]; exact .natLit hcell
  case Str.Str => subst hr; subst hs; exact .strLit hcell

/-- `Terms::node` over decoded children: the new handle decodes to the expected raw term. -/
theorem node_raw {t t' : term.Terms} {n : expr_ast.Node} {i : U32} {r : RawTerm}
    (hwf : StorageWF t.scope) (hr : RawOfNode (arenaCell t.scope.nodes) n r)
    (h : term.Terms.node t n = ok (i, t')) :
    StorageWF t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i r := by
  obtain ⟨hw, hx, hu, hf, -⟩ := terms_node_spec hwf h
  exact ⟨hw, hx, hu, found_raw hf (hr.mono hx)⟩

theorem app_raw {t t' : term.Terms} {f a i : U32} {rf ra : RawTerm} (hwf : StorageWF t.scope)
    (hf : RawTermDenotes (arenaCell t.scope.nodes) f rf)
    (ha : RawTermDenotes (arenaCell t.scope.nodes) a ra)
    (h : term.Terms.app t f a = ok (i, t')) :
    StorageWF t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (.app rf ra) := by
  unfold term.Terms.app at h
  exact node_raw (n := .App f a) hwf ⟨rf, ra, rfl, hf, ha⟩ h

/-- `Terms::apps` (`term.rs:247-252`): applies `f` to the arguments left to right. -/
theorem apps_loop_raw :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = ok out → ∀ (rf : RawTerm) (ras : List RawTerm),
      StorageWF t.scope → RawTermDenotes (arenaCell t.scope.nodes) f rf →
      List.Forall₂ (RawTermDenotes (arenaCell t.scope.nodes)) (iter.slice.val.drop iter.i) ras →
      StorageWF out.2.scope ∧ ArenaExtends t.scope.nodes out.2.scope.nodes ∧ out.2.u = t.u ∧
        RawTermDenotes (arenaCell out.2.scope.nodes) out.1 (ras.foldl .app rf) := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out h rf ras hwf hf hargs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    rw [hdrop] at hargs
    cases hargs with
    | cons ha hrest =>
      obtain ⟨⟨f1, t1⟩, happ, h⟩ := bind_eq_ok h
      obtain ⟨hw1, hx1, hu1, hf1⟩ := app_raw hwf hf ha happ
      obtain ⟨hw2, hx2, hu2, hres⟩ := ih _ _ _ _ h _ _ hw1 hf1
        (List.Forall₂.imp (fun _ _ hr => hr.mono hx1) hrest)
      exact ⟨hw2, hx1.trans hx2, hu2.trans hu1, hres⟩
  · rename_i hnlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    have hnil : iter.slice.val.drop iter.i = [] :=
      List.drop_eq_nil_of_le (by simp [Slice.len] at hnlt; omega)
    rw [hnil] at hargs
    cases hargs
    exact ⟨hwf, ArenaExtends.refl _, rfl, hf⟩

theorem apps_raw {t t' : term.Terms} {f i : U32} {args : Slice U32} {rf : RawTerm}
    {ras : List RawTerm} (hwf : StorageWF t.scope)
    (hf : RawTermDenotes (arenaCell t.scope.nodes) f rf)
    (hargs : List.Forall₂ (RawTermDenotes (arenaCell t.scope.nodes)) args.val ras)
    (h : term.Terms.apps t f args = ok (i, t')) :
    StorageWF t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (ras.foldl .app rf) := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  exact apps_loop_raw _ _ _ _ h rf ras hwf hf (by simpa using hargs)

private theorem from_slice_loop_val (values : Slice U32) :
    ∀ (copied : alloc.vec.Vec U32) (i : Usize) (out : alloc.vec.Vec U32),
      expr_ast.universe_args.UniverseArgs.from_slice_loop values copied i = ok out →
      i.val ≤ values.val.length → out.val = copied.val ++ values.val.drop i.val := by
  partial_induct expr_ast.universe_args.UniverseArgs.from_slice_loop
  intro loop ih copied i out h hi
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : i.val < values.val.length := by simpa [Slice.len] using hlt
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3v : i3.val = i.val + 1 := by
      have hadd : UScalar.add i 1#usize = ok i3 := hi3
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    have hxv : x = values.val[i.val] := by
      have := Slice.index_usize_spec values i hlt'
      rw [hx, WP.spec_ok] at this
      exact this
    have hc1v : c1.val = copied.val ++ [x] := by
      unfold alloc.vec.Vec.push at hc1
      dsimp only at hc1
      split at hc1
      · cases Result.ok_injective hc1; simp
      · simp at hc1
    rw [ih _ _ _ h (by omega), hc1v, hi3v, hxv, List.append_assoc, List.singleton_append,
      ← List.cons_getElem_drop_succ (h := hlt')]
  · rename_i hnlt
    cases Result.ok_injective h
    have : values.val.length ≤ i.val := by simp [Slice.len] at hnlt; omega
    simp [List.drop_eq_nil_of_le this]

theorem universe_args_toList {us : Slice U32} {ua : expr_ast.universe_args.UniverseArgs}
    (h : term.universe_args us = ok ua) : UniverseArgs.toList ua = us.val := by
  unfold term.universe_args expr_ast.universe_args.UniverseArgs.from_slice at h
  obtain ⟨copied, hc, h⟩ := bind_eq_ok h
  have hcv : copied.val = us.val := by
    simpa [alloc.vec.Vec.new] using from_slice_loop_val us _ _ _ hc (Nat.zero_le _)
  unfold expr_ast.universe_args.UniverseArgs.new at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · rename_i hemp
    cases Result.ok_injective h
    simp only [UniverseArgs.toList]
    have : copied.val = [] := by simpa using hemp
    rw [← hcv, this]
  · simp only [lift, bind_ok] at h
    cases Result.ok_injective h
    simp only [UniverseArgs.toList]
    rw [← hcv]
    rfl

theorem constant_raw {t t' : term.Terms} {n i : U32} {us : Slice U32} (hwf : StorageWF t.scope)
    (h : term.Terms.constant t n us = ok (i, t')) :
    StorageWF t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (.const n us.val) := by
  unfold term.Terms.constant at h
  obtain ⟨ua, hua, h⟩ := bind_eq_ok h
  have := node_raw (n := .Const n ua) (r := .const n (UniverseArgs.toList ua)) hwf rfl h
  rw [universe_args_toList hua] at this
  exact this

#print axioms node_raw
#print axioms apps_raw
#print axioms constant_raw

end Layered.Terms
