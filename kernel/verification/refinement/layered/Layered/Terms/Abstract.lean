import Layered.Terms.Close

/-!
# Abstraction on Terms (`term.rs`: `abstract_free`)

`Terms::abstract_free e var depth` replaces free variable `var` in `e` by de Bruijn index
`depth`, through `scope_adapter::close`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- `Terms::node` keeps `StoreOK` and returns a handle decoding to the expected raw term. -/
theorem terms_node_store_ok {t t' : term.Terms} {node : expr_ast.Node} {i : U32} {r : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hr : RawOfNode (arenaCell t.scope.nodes) node r)
    (h : term.Terms.node t node = ok (i, t')) :
    StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i r := by
  obtain ⟨_, hx, hu, hraw⟩ := node_raw hok.terms.wf hr h
  refine ⟨?_, hx, hu, hraw⟩
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.construct at hc
    obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hbt
      obtain ⟨leaf, hleaf, hc⟩ := bind_eq_ok hc
      have hin := levels_before_true (hbt ▸ hb)
      rw [arena_len_spec hlen] at hin
      exact (storage_node_store_ok hok (fun hf => parameters_false hok.terms.levelsWF (hf ▸ hleaf))
        hin hc).1
    · cases Result.ok_injective hc

/-- `Terms::abstract_free` (`term.rs:273-278`). -/
theorem abstract_free_ok {t t' : term.Terms} {e var depth r : U32} (hok : StoreOK t.u.levels t.scope)
    (h : term.Terms.abstract_free t e var depth = ok (r, t')) :
    StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw →
        RawTermDenotes (arenaCell t'.scope.nodes) r (raw.close var depth.val) := by
  unfold term.Terms.abstract_free at h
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
    refine ⟨hok, ArenaExtends.refl _, rfl, fun raw hraw => ?_⟩
    rw [RawTerm.close_of_freeBound_le _ (by rw [← hok.terms.free e m raw hmc hraw]; exact hle)]
    exact hraw
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨target, t1⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hx1, hu1, _⟩ := terms_node_store_ok (node := .Free var) (r := .free var) hok rfl hnode
    have hcellT : arenaCell t1.scope.nodes target.val = some (.Free var) := by
      obtain ⟨_, _, _, hf, -⟩ := terms_node_spec hok.terms.wf hnode
      obtain ⟨old, hc, hs⟩ := hf
      cases old <;> simp only [NodeSame] at hs
      subst hs; exact hc
    obtain ⟨⟨o, s⟩, hcl, h⟩ := bind_eq_ok h
    unfold scope_backend.Storage.close at hcl
    obtain ⟨hst, hxs, hres⟩ := close_atom_ok target var _ _ _ _ hcl hok1 hcellT
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    cases o with
    | none => simp [core.option.Option.expect] at hi
    | some r' =>
      simp only [core.option.Option.expect] at hi
      cases Result.ok_injective hi
      exact ⟨hst, hx1.trans hxs, hu1, fun raw hraw => hres _ rfl raw (hraw.mono hx1)⟩

#print axioms abstract_free_ok

end Layered.Terms
