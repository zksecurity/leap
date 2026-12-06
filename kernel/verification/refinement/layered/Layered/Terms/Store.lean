import Layered.Terms.Cache

/-!
# The Term Store Invariant (`scope_backend::Storage`)

`StoreOK` extends `TermStoreOK` with the store's caches: `free_names` registers exactly the cells
holding a free variable (so each variable has one cell), and every `abstract_cache` entry is a
correct abstraction. `Storage::node` keeps it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- Abstracting free variable `v` to de Bruijn index `d` (`verified_scope_engine::close_atom`);
existing bound indices are kept. -/
def _root_.Leap.Refinement.Terms.RawTerm.close (v : U32) (d : Nat) : RawTerm → RawTerm
  | .free w => if w = v then .bound d else .free w
  | .app f a => .app (f.close v d) (a.close v d)
  | .lam t b => .lam (t.close v d) (b.close v (d + 1))
  | .pi t b => .pi (t.close v d) (b.close v (d + 1))
  | .letE t x b => .letE (t.close v d) (x.close v d) (b.close v (d + 1))
  | .proj n i s => .proj n i (s.close v d)
  | t => t

theorem cache_get_eq {c : verified_cache.Cache} {a b d : U32} {o : Option U32}
    (h : verified_cache.Cache.get c (a, b, d) = ok o) :
    ∀ k, verified_cache.pack a b d = ok k → o = c.data.contents.lookup k := by
  intro k hk
  unfold verified_cache.Cache.get at h
  obtain ⟨k', hk', h⟩ := bind_eq_ok h
  rw [hk] at hk'
  cases Result.ok_injective hk'
  obtain ⟨o', ho', h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.get at ho'
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u128⟩] at ho'
  simp only [bind_ok] at ho'
  have := Result.ok_injective ho'
  cases o' with
  | none =>
    cases Result.ok_injective h
    simp only [KernelModel.FiniteMap.lookup, id] at this ⊢
    rw [← this]
  | some v' =>
    cases Result.ok_injective h
    simp only [KernelModel.FiniteMap.lookup, id] at this ⊢
    rw [← this]

/-- `free_names` registers exactly the free-variable cells. -/
structure FreeNamesOK (s : scope_backend.Storage) : Prop where
  sound : ∀ v idx, CacheHas s.free_names v 0#u32 0#u32 idx → arenaCell s.nodes idx.val = some (.Free v)
  complete : ∀ (e v : U32), arenaCell s.nodes e.val = some (.Free v) → CacheHas s.free_names v 0#u32 0#u32 e

theorem FreeNamesOK.unique {s : scope_backend.Storage} (h : FreeNamesOK s) {e1 e2 v : U32}
    (h1 : arenaCell s.nodes e1.val = some (.Free v)) (h2 : arenaCell s.nodes e2.val = some (.Free v)) :
    e1 = e2 := by
  obtain ⟨k1, hk1, hl1⟩ := h.complete e1 v h1
  obtain ⟨k2, hk2, hl2⟩ := h.complete e2 v h2
  rw [hk1] at hk2
  cases Result.ok_injective hk2
  rw [hl1] at hl2
  exact Option.some.inj hl2

/-- Every `abstract_cache` entry `(e, target, d) ↦ r` abstracts the variable of cell `target`. -/
def AbstractOK (s : scope_backend.Storage) : Prop :=
  ∀ e t d r, CacheHas s.abstract_cache e t d r → ∃ v raw,
    arenaCell s.nodes t.val = some (.Free v) ∧ RawTermDenotes (arenaCell s.nodes) e raw ∧
    RawTermDenotes (arenaCell s.nodes) r (raw.close v d.val)

/-- Every `subst_cache` entry `(e, v, d) ↦ r` substitutes `v` for the loose variable `d` of `e`. -/
def SubstOK (s : scope_backend.Storage) : Prop :=
  ∀ e v d r, CacheHas s.subst_cache e v d r → ∃ te tv, RawTermDenotes (arenaCell s.nodes) e te ∧
    RawTermDenotes (arenaCell s.nodes) v tv ∧ RawTermDenotes (arenaCell s.nodes) r (te.substOne tv d.val)

/-- Every `block_cache` entry `(e, 0, d) ↦ r` substitutes the current arguments from depth `d`. -/
def BlockOK (s : scope_backend.Storage) : Prop :=
  ∀ e d r, CacheHas s.block_cache e 0#u32 d r → ∃ t args, RawTermDenotes (arenaCell s.nodes) e t ∧
    List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) s.values.val args ∧
    RawTermDenotes (arenaCell s.nodes) r (t.substBlock args d.val)

/-- The substitution arguments are terms of the store. -/
def ValuesOK (s : scope_backend.Storage) : Prop :=
  ∀ h ∈ s.values.val, ∃ r, RawTermDenotes (arenaCell s.nodes) h r

/-- The term store invariant over the level arena `L`. -/
structure StoreOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage) : Prop where
  terms : TermStoreOK L s
  freeNames : FreeNamesOK s
  abstracts : AbstractOK s
  substs : SubstOK s
  blocks : BlockOK s
  values : ValuesOK s

theorem SubstOK.mono {s s' : scope_backend.Storage} (h : SubstOK s) (hx : ArenaExtends s.nodes s'.nodes)
    (hc : s'.subst_cache = s.subst_cache) : SubstOK s' := fun e v d r hh => by
  rw [hc] at hh
  obtain ⟨te, tv, h1, h2, h3⟩ := h e v d r hh
  exact ⟨te, tv, h1.mono hx, h2.mono hx, h3.mono hx⟩

theorem BlockOK.mono {s s' : scope_backend.Storage} (h : BlockOK s) (hx : ArenaExtends s.nodes s'.nodes)
    (hc : s'.block_cache = s.block_cache) (hv : s'.values = s.values) : BlockOK s' := fun e d r hh => by
  rw [hc] at hh
  obtain ⟨t, args, h1, h2, h3⟩ := h e d r hh
  exact ⟨t, args, h1.mono hx, by rw [hv]; exact h2.imp (fun _ _ hr => hr.mono hx), h3.mono hx⟩

theorem ValuesOK.mono {s s' : scope_backend.Storage} (h : ValuesOK s) (hx : ArenaExtends s.nodes s'.nodes)
    (hv : s'.values = s.values) : ValuesOK s' := fun x hx' => by
  rw [hv] at hx'
  obtain ⟨r, hr⟩ := h x hx'
  exact ⟨r, hr.mono hx⟩

theorem AbstractOK.mono {s s' : scope_backend.Storage} (h : AbstractOK s)
    (hx : ArenaExtends s.nodes s'.nodes) (hc : s'.abstract_cache = s.abstract_cache) :
    AbstractOK s' := fun e t d r hh => by
  rw [hc] at hh
  obtain ⟨v, raw, h1, h2, h3⟩ := h e t d r hh
  exact ⟨v, raw, hx _ _ h1, h2.mono hx, h3.mono hx⟩

private theorem cache_insert_contents {c c' : verified_cache.Cache} {a b d v : U32}
    (h : verified_cache.Cache.insert c (a, b, d) v = ok c') :
    ∃ k, verified_cache.pack a b d = ok k ∧ c'.data.contents = c.data.contents.put k v := by
  unfold verified_cache.Cache.insert at h
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, m'⟩, hins, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨k, hk, ?_⟩
  unfold std.collections.hash.map.HashMap.insert at hins
  rw [KernelModel.search_identity _ Leap.Refinement.Models.eqSpec_u128] at hins
  simp only [bind_ok] at hins
  obtain ⟨m2, hm2, hins⟩ := bind_eq_ok hins
  cases Result.ok_injective hins
  unfold KernelModel.withContents at hm2
  split at hm2
  · split at hm2
    · cases Result.ok_injective hm2; rfl
    · simp at hm2
  · rename_i p hp
    have hpk : p.1 = k := by
      have := List.find?_some hp
      simpa using this
    split at hm2
    · cases Result.ok_injective hm2; simp only [hpk]
    · simp at hm2

theorem cache_insert_self {c c' : verified_cache.Cache} {a b d v : U32}
    (h : verified_cache.Cache.insert c (a, b, d) v = ok c') : CacheHas c' a b d v := by
  obtain ⟨k, hk, hc⟩ := cache_insert_contents h
  exact ⟨k, hk, by rw [hc, KernelModel.FiniteMap.lookup_put_same]⟩

theorem cache_insert_other {c c' : verified_cache.Cache} {a b d v a' b' d' v' : U32}
    (h : verified_cache.Cache.insert c (a, b, d) v = ok c') (hne : ¬ (a' = a ∧ b' = b ∧ d' = d))
    (hh : CacheHas c a' b' d' v') : CacheHas c' a' b' d' v' := by
  obtain ⟨k, hk, hc⟩ := cache_insert_contents h
  obtain ⟨k', hk', hl⟩ := hh
  refine ⟨k', hk', ?_⟩
  have hkk : k' ≠ k := fun hkk => by
    subst hkk
    exact hne (cache_pack_inj hk' hk)
  rw [hc, KernelModel.FiniteMap.lookup_put_other _ _ _ _ hkk]
  exact hl

theorem free_variable_store_ok {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {var i : U32} (hok : StoreOK L s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    StoreOK L s' ∧ ArenaExtends s.nodes s'.nodes := by
  obtain ⟨hterms, hx⟩ := free_variable_ok hok.terms h
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  cases sm with
  | inr p =>
    have hp : p.2 = s := by
      cases o with
      | none => cases Result.ok_injective hsm
      | some idx =>
        simp only [lift, bind_ok] at hsm
        obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
        obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
        split at hs1
        · cases Result.ok_injective hs1; cases Result.ok_injective hsm
        · obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          split at hs2
          · split at hs2
            · cases Result.ok_injective hs2; cases Result.ok_injective hs1
              cases Result.ok_injective hsm; rfl
            · cases Result.ok_injective hs2; cases Result.ok_injective hs1
              cases Result.ok_injective hsm
          · cases Result.ok_injective hs2; cases Result.ok_injective hs1
            cases Result.ok_injective hsm
    have hs' : s' = p.2 := by cases Result.ok_injective h; rfl
    rw [hs', hp]
    exact ⟨hok, ArenaExtends.refl _⟩
  | inl _ =>
    -- On a miss no cell holds `Free var`.
    have hnone : ∀ e : U32, arenaCell s.nodes e.val ≠ some (.Free var) := by
      intro e he
      obtain ⟨k, hk, hl⟩ := hok.freeNames.complete e var he
      have hoe := cache_get_eq ho k hk
      rw [hl] at hoe
      subst hoe
      simp only [lift, bind_ok] at hsm
      obtain ⟨o1, ho1, hsm⟩ := bind_eq_ok hsm
      have ho1' := arena_try_get ho1 hok.terms.nodesWF
      rw [cast_usize_val, he] at ho1'
      subst ho1'
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      simp only [↓reduceIte] at hs2
      cases Result.ok_injective hs2
      cases Result.ok_injective hs1
      cases Result.ok_injective hsm
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h
      | some val1 =>
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨m, _, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hl := arena_len_spec hlen
        have hb : arenaLen s.nodes + 1 ≤ Usize.max + 1 := by
          have := len.hBounds
          simp only [UScalarTy.numBits] at this
          have hm' : Usize.max + 1 = 2 ^ System.Platform.numBits := by
            simp [Usize.max, Usize.numBits]
          omega
        obtain ⟨_, _, _, hcnew, hother⟩ := arena_push_spec hok.terms.nodesWF hb ha
        have hv1 : i.val = arenaLen s.nodes := by rw [next_index_some ho2, hl]
        refine ⟨⟨hterms, ⟨?_, ?_⟩, hok.abstracts.mono hx rfl, hok.substs.mono hx rfl, hok.blocks.mono hx rfl rfl,
          hok.values.mono hx rfl⟩, hx⟩
        · intro v idx hh
          rcases cache_insert_has hc hh with ⟨rfl, _, _, rfl⟩ | hold
          · rw [hv1]; exact hcnew
          · exact hx _ _ (hok.freeNames.sound v idx hold)
        · intro e v he
          by_cases heq : e.val = arenaLen s.nodes
          · rw [heq, hcnew] at he
            cases he
            have hev : e = i := UScalar.eq_of_val_eq (by rw [heq, hv1])
            subst hev
            exact cache_insert_self hc
          · rw [hother _ heq] at he
            apply cache_insert_other hc _ (hok.freeNames.complete e v he)
            rintro ⟨rfl, _, _⟩
            exact hnone e he
    · cases Result.ok_injective h

theorem storage_node_store_ok {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {node : expr_ast.Node}
    {leaf uh : Bool} {i : U32} (hok : StoreOK L s)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node)
    (h : scope_backend.Storage.node s node leaf uh = ok (some i, s')) :
    StoreOK L s' ∧ ArenaExtends s.nodes s'.nodes := by
  obtain ⟨hterms, hx⟩ := storage_node_ok hok.terms hleaf hin h
  unfold scope_backend.Storage.node at h
  split at h
  · exact free_variable_store_ok hok h
  · rename_i hnf
    obtain ⟨len, hlen, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      cases sm with
      | inr p =>
        have hp : p.2 = s := by
          split at hsm
          · obtain ⟨ib, _, hsm⟩ := bind_eq_ok hsm
            obtain ⟨o, _, hsm⟩ := bind_eq_ok hsm
            cases o with
            | none => cases Result.ok_injective hsm
            | some _ => cases Result.ok_injective hsm; rfl
          · cases Result.ok_injective hsm
        have hs' : s' = p.2 := by cases Result.ok_injective h; rfl
        rw [hs', hp]
        exact ⟨hok, ArenaExtends.refl _⟩
      | inl _ =>
        obtain ⟨o, ho, h⟩ := bind_eq_ok h
        cases o with
        | none => cases Result.ok_injective h
        | some val =>
          obtain ⟨o1, _, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h
          | some m =>
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            obtain ⟨a1, _, h⟩ := bind_eq_ok h
            have hl := arena_len_spec hlen
            have hb : arenaLen s.nodes + 1 ≤ Usize.max + 1 := by
              have := len.hBounds
              simp only [UScalarTy.numBits] at this
              have hm' : Usize.max + 1 = 2 ^ System.Platform.numBits := by
                simp [Usize.max, Usize.numBits]
              omega
            obtain ⟨_, hxa, _, hcnew, hother⟩ := arena_push_spec hok.terms.nodesWF hb ha
            have hfn : ∀ (s'' : scope_backend.Storage), s''.nodes = a →
                s''.free_names = s.free_names → s''.abstract_cache = s.abstract_cache →
                FreeNamesOK s'' ∧ AbstractOK s'' := by
              intro s'' hn hf ha'
              refine ⟨⟨fun v idx hh => ?_, fun e v he => ?_⟩, hok.abstracts.mono (hn ▸ hxa) ha'⟩
              · rw [hf] at hh; rw [hn]; exact hxa _ _ (hok.freeNames.sound v idx hh)
              · rw [hf]
                rw [hn] at he
                by_cases heq : e.val = arenaLen s.nodes
                · rw [heq, hcnew] at he
                  cases he
                  exact absurd rfl (hnf v)
                · rw [hother _ heq] at he
                  exact hok.freeNames.complete e v he
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨th, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              have := hfn { s with nodes := a, «meta» := a1, hints := th } rfl rfl rfl
              exact ⟨⟨hterms, this.1, this.2, hok.substs.mono hx rfl, hok.blocks.mono hx rfl rfl,
                hok.values.mono hx rfl⟩, hx⟩
            · cases Result.ok_injective h
              have := hfn { s with nodes := a, «meta» := a1 } rfl rfl rfl
              exact ⟨⟨hterms, this.1, this.2, hok.substs.mono hx rfl, hok.blocks.mono hx rfl rfl,
                hok.values.mono hx rfl⟩, hx⟩
    · cases Result.ok_injective h

#print axioms storage_node_store_ok

end Layered.Terms
