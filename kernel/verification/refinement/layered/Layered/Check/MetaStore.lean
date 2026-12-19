import Layered.Check.GenerateInnerOk

/-!
# Rows written in order, and the store across the inductive metadata

Facts about row functions updated along a list of declarations, and the transport of a fresh checking store's invariant across `install_inductive_metadata`, which replaces the formers' rows by their metadata rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem foldl_update_mem_or {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32) (d : env.Decl),
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = some d →
      (∃ x ∈ xs, key x = n ∧ d = val x) ∨ (base n = some d ∧ ∀ x ∈ xs, key x ≠ n)
  | [], base, n, d, h => .inr ⟨h, fun _ hm => nomatch hm⟩
  | x :: xs, base, n, d, h => by
    rcases foldl_update_mem_or key val xs (Function.update base (key x) (some (val x))) n d h with
      ⟨y, hy, hkn, hdv⟩ | ⟨hb, hne⟩
    · exact .inl ⟨y, List.mem_cons_of_mem _ hy, hkn, hdv⟩
    · by_cases hxn : key x = n
      · rw [hxn, Function.update_self] at hb
        exact .inl ⟨x, List.mem_cons_self, hxn, (Option.some.inj hb).symm⟩
      · rw [Function.update_of_ne (Ne.symm hxn)] at hb
        refine .inr ⟨hb, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxn
        · exact hne y hy'

theorem foldl_update_mem_index {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32) (d : env.Decl),
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = some d →
      (∃ (j : Nat) (hj : j < xs.length), key (xs[j]'hj) = n ∧ d = val (xs[j]'hj)) ∨
        (base n = some d ∧ ∀ x ∈ xs, key x ≠ n) := by
  intro xs base n d h
  rcases foldl_update_mem_or key val xs base n d h with ⟨x, hx, hkn, hdv⟩ | hbase
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact .inl ⟨j, hj, hkn, hdv⟩
  · exact .inr hbase

/-- A `foldl` of updates with distinct names holds each written row at its name. -/
theorem foldl_update_nodup_get {r : U32 → Option env.Decl} :
    ∀ (ds : List env.Decl), (ds.map (·.name)).Nodup → ∀ d ∈ ds,
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r d.name =
        some d := by
  intro ds hnd d hd
  induction ds generalizing r with
  | nil => cases hd
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [List.foldl_cons]
      have hfold : List.foldl (fun (r : U32 → Option env.Decl) (e : env.Decl) =>
          Function.update r e.name (some e)) (Function.update r d.name (some d)) xs d.name =
          Function.update r d.name (some d) d.name :=
        foldl_update_eq_of_forall_ne (·.name) (fun x => x) xs _ d.name
          (fun y hy he => hnd.1 (he ▸ List.mem_map_of_mem hy))
      rw [hfold]
      simp
    · exact ih hnd.2 hd



end Layered.Check
