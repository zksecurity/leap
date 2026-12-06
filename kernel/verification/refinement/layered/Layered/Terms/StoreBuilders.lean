import Layered.Terms.Abstract
import Layered.Terms.Builders

/-!
# Term Builders on the Term Store (`term.rs`: `app`, `apps`, `constant`)

The builders of `Builders` keep the term store invariant `StoreOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

theorem app_store_ok {t t' : term.Terms} {f a i : U32} {rf ra : RawTerm} (hok : StoreOK t.u.levels t.scope)
    (hf : RawTermDenotes (arenaCell t.scope.nodes) f rf)
    (ha : RawTermDenotes (arenaCell t.scope.nodes) a ra)
    (h : term.Terms.app t f a = ok (i, t')) :
    StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (.app rf ra) := by
  unfold term.Terms.app at h
  exact terms_node_store_ok (node := .App f a) hok ⟨rf, ra, rfl, hf, ha⟩ h

theorem apps_loop_store_ok :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = ok out → ∀ (rf : RawTerm) (ras : List RawTerm),
      StoreOK t.u.levels t.scope → RawTermDenotes (arenaCell t.scope.nodes) f rf →
      List.Forall₂ (RawTermDenotes (arenaCell t.scope.nodes)) (iter.slice.val.drop iter.i) ras →
      StoreOK out.2.u.levels out.2.scope ∧ ArenaExtends t.scope.nodes out.2.scope.nodes ∧ out.2.u = t.u ∧
        RawTermDenotes (arenaCell out.2.scope.nodes) out.1 (ras.foldl .app rf) := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out h rf ras hok hf hargs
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
      obtain ⟨hw1, hx1, hu1, hf1⟩ := app_store_ok hok hf ha happ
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
    exact ⟨hok, ArenaExtends.refl _, rfl, hf⟩

theorem apps_store_ok {t t' : term.Terms} {f i : U32} {args : Slice U32} {rf : RawTerm}
    {ras : List RawTerm} (hok : StoreOK t.u.levels t.scope)
    (hf : RawTermDenotes (arenaCell t.scope.nodes) f rf)
    (hargs : List.Forall₂ (RawTermDenotes (arenaCell t.scope.nodes)) args.val ras)
    (h : term.Terms.apps t f args = ok (i, t')) :
    StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (ras.foldl .app rf) := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  exact apps_loop_store_ok _ _ _ _ h rf ras hok hf (by simpa using hargs)

theorem constant_store_ok {t t' : term.Terms} {n i : U32} {us : Slice U32} (hok : StoreOK t.u.levels t.scope)
    (h : term.Terms.constant t n us = ok (i, t')) :
    StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (.const n us.val) := by
  unfold term.Terms.constant at h
  obtain ⟨ua, hua, h⟩ := bind_eq_ok h
  have := terms_node_store_ok (node := .Const n ua) (r := .const n (UniverseArgs.toList ua)) hok rfl h
  rw [universe_args_toList hua] at this
  exact this

end Layered.Terms
