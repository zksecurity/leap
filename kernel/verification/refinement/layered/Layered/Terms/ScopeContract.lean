import Layered.Terms.Close
import Layered.Check.Unwind
import Layered.Nbe.TableHas

/-!
# The Term Store as a Scope Store (`scope_backend::Storage: scope_store::Store`)

`storeContract L args` instantiates `ScopeStoreContract` for the term store: handles denote the raw
terms they decode to, the invariant is `StoreOK L` together with the substitution arguments decoding
to `args`, and a store extends another when its node arena does and its arguments are the same. The
generic soundness of `verified_scope_engine::{shift, block, subst}` then applies to `Storage`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

variable {L : verified_arena.Arena level_ast.Univ}

local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

theorem RawTerm.maxBound_eq_looseBound (t : RawTerm) : t.maxBound = t.looseBound := by
  induction t <;> simp_all [RawTerm.maxBound, RawTerm.looseBound]

theorem forall2_denotes_functional {nodes : Nat → Option expr_ast.Node} :
    ∀ {hs : List U32} {a b : List RawTerm}, List.Forall₂ (RawTermDenotes nodes) hs a →
      List.Forall₂ (RawTermDenotes nodes) hs b → a = b
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [h1.functional h2, forall2_denotes_functional t1 t2]

theorem cache_clear_empty {c c' : verified_cache.Cache} (h : verified_cache.Cache.clear c = ok c')
    {a b d v : U32} : ¬ CacheHas c' a b d v := by
  unfold verified_cache.Cache.clear std.collections.hash.map.HashMap.clear at h
  simp only [bind_ok] at h
  cases Result.ok_injective h
  rintro ⟨k, _, hl⟩
  simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

/-! ### Store operations keep the substitution arguments -/

theorem free_variable_values {s s' : scope_backend.Storage} {var : U32} {o : Option U32}
    (h : scope_backend.Storage.free_variable s var = ok (o, s')) : s'.values = s.values := by
  unfold scope_backend.Storage.free_variable at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

theorem storage_node_values {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    {o : Option U32} (h : scope_backend.Storage.node s node leaf uh = ok (o, s')) :
    s'.values = s.values := by
  unfold scope_backend.Storage.node at h
  unwind h
  all_goals first
    | exact free_variable_values h
    | (cases Result.ok_injective h; rfl)

/-- `Store::intern` keeps the invariant, grows the node arena, keeps the arguments, and a returned
handle holds the node the shape describes. -/
theorem store_intern {s s' : scope_backend.Storage} {sh : scope_store.Shape} {o : Option U32}
    (hok : StoreOK L s) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok (o, s')) :
    StoreOK L s' ∧ ArenaExtends s.nodes s'.nodes ∧ s'.values = s.values ∧
      ∀ r, o = some r → ∀ node, scope_backend.make_node sh = ok (some node) → Found s'.nodes node r := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  split at h
  · unwind h
    all_goals (cases Result.ok_injective h
               exact ⟨hok, ArenaExtends.refl _, rfl, fun _ _ _ hmk => by
                 simp [scope_backend.make_node] at hmk⟩)
  · obtain ⟨mo, hmo, h⟩ := bind_eq_ok h
    cases mo with
    | none =>
      cases Result.ok_injective h
      exact ⟨hok, ArenaExtends.refl _, rfl, fun _ hr => by cases hr⟩
    | some node =>
      dsimp only at h
      cases o with
      | none =>
        cases storage_node_none h
        exact ⟨hok, ArenaExtends.refl _, rfl, fun _ hr => by cases hr⟩
      | some i =>
        obtain ⟨hst, hx⟩ :=
          storage_node_store_ok hok (fun _ => make_node_levels hmo) (make_node_levels hmo) h
        obtain ⟨_, _, hf, -⟩ := storage_node_spec hok.terms.wf h
        refine ⟨hst, hx, storage_node_values h, fun r hr node' hmk => ?_⟩
        cases hr
        rw [hmo] at hmk
        cases Option.some.inj (Result.ok_injective hmk)
        exact hf

/-! ### Reads -/

theorem store_bound {s : scope_backend.Storage} {e : U32} {t : RawTerm} {b : U64} (hok : StoreOK L s)
    (hd : RawTermDenotes (arenaCell s.nodes) e t) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound s e = ok b) : t.maxBound ≤ b.val := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound at h
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hmc := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hmc
  rw [RawTerm.maxBound_eq_looseBound, (hok.terms.exact e m t hmc hd).loose_ok h]

theorem store_argument {s : scope_backend.Storage} {i : Usize} {x : U32} (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument s i = ok x) :
    s.values.val[i.val]? = some x := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument at h
  exact Layered.Nbe.vec_index h

/-! ### Caches -/

theorem cached_subst_some {s : scope_backend.Storage} {e v d r : U32} {te tv : RawTerm}
    (hok : StoreOK L s) (he : RawTermDenotes (arenaCell s.nodes) e te)
    (hv : RawTermDenotes (arenaCell s.nodes) v tv) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_subst s e v d = ok (some r)) :
    RawTermDenotes (arenaCell s.nodes) r (te.substOne tv d.val) := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_subst at h
  obtain ⟨te', tv', h1, h2, h3⟩ := hok.substs e v d r (cache_get_some h)
  rw [he.functional h1, hv.functional h2]
  exact h3

theorem cached_block_some {s : scope_backend.Storage} {e d r : U32} {t : RawTerm} {args : List RawTerm}
    (hok : StoreOK L s) (hargs : List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) s.values.val args)
    (he : RawTermDenotes (arenaCell s.nodes) e t) (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_block s e d = ok (some r)) :
    RawTermDenotes (arenaCell s.nodes) r (t.substBlock args d.val) := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_block at h
  obtain ⟨t', args', h1, h2, h3⟩ := hok.blocks e d r (cache_get_some h)
  rw [he.functional h1, forall2_denotes_functional hargs h2]
  exact h3

theorem save_subst_ok {s s' : scope_backend.Storage} {e v d r : U32} {te tv : RawTerm}
    (hok : StoreOK L s) (he : RawTermDenotes (arenaCell s.nodes) e te)
    (hv : RawTermDenotes (arenaCell s.nodes) v tv)
    (hr : RawTermDenotes (arenaCell s.nodes) r (te.substOne tv d.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = ok s') : StoreOK L s' ∧ s'.nodes = s.nodes ∧ s'.values = s.values := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at h
  have key : ∀ c c1 : verified_cache.Cache,
      (∀ e' v' d' r', CacheHas c e' v' d' r' → CacheHas s.subst_cache e' v' d' r') →
      verified_cache.Cache.insert c (e, v, d) r = ok c1 → StoreOK L { s with subst_cache := c1 } := by
    intro c c1 hc hins
    refine ⟨hok.terms, ⟨hok.freeNames.sound, hok.freeNames.complete⟩, hok.abstracts, ?_, hok.blocks,
      hok.values⟩
    intro e' v' d' r' hh
    rcases cache_insert_has hins hh with ⟨rfl, rfl, rfl, rfl⟩ | hold
    · exact ⟨te, tv, he, hv, hr⟩
    · exact hok.substs e' v' d' r' (hc _ _ _ _ hold)
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨key c c1 (fun _ _ _ _ hh => absurd hh (cache_clear_empty hc)) hc1, rfl, rfl⟩
  · obtain ⟨c, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨key _ c (fun _ _ _ _ hh => hh) hc, rfl, rfl⟩

theorem save_block_ok {s s' : scope_backend.Storage} {e d r : U32} {t : RawTerm} {args : List RawTerm}
    (hok : StoreOK L s) (hargs : List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) s.values.val args)
    (he : RawTermDenotes (arenaCell s.nodes) e t)
    (hr : RawTermDenotes (arenaCell s.nodes) r (t.substBlock args d.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e d r = ok s') : StoreOK L s' ∧ s'.nodes = s.nodes ∧ s'.values = s.values := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨⟨hok.terms, ⟨hok.freeNames.sound, hok.freeNames.complete⟩, hok.abstracts, hok.substs, ?_,
    hok.values⟩, rfl, rfl⟩
  intro e' d' r' hh
  rcases cache_insert_has hc hh with ⟨rfl, -, rfl, rfl⟩ | hold
  · exact ⟨t, args, he, hargs, hr⟩
  · exact hok.blocks e' d' r' hold

/-! ### The contract -/

/-- The term store over the level arena `L` whose substitution arguments decode to `args`. -/
structure ScopeInv (L : verified_arena.Arena level_ast.Univ) (args : List RawTerm)
    (s : scope_backend.Storage) : Prop where
  store : StoreOK L s
  args : List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) s.values.val args

/-- `scope_backend::Storage` satisfies the scope store contract for substitution arguments `args`. -/
def storeContract (L : verified_arena.Arena level_ast.Univ) (args : List RawTerm) :
    ScopeStoreContract SI where
  inv := ScopeInv L args
  extendsSt s s' := ArenaExtends s.nodes s'.nodes ∧ s'.values = s.values
  denotes s e t := RawTermDenotes (arenaCell s.nodes) e t
  argsOf _ := args
  ext_refl _ := ⟨ArenaExtends.refl _, rfl⟩
  ext_trans h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  denotes_mono h hd := hd.mono h.1
  args_mono _ := rfl
  bound_spec hinv hd h := store_bound hinv.store hd h
  shape_spec := by
    intro s e t sh hinv hd h
    obtain ⟨n, hn, hsh⟩ := shape_cell hinv.store h
    have hr := raw_inv hn hd
    cases n <;> simp only [verified_metadata.shape] at hsh <;> cases Result.ok_injective hsh <;>
      simp only [RawOfNode] at hr
    all_goals first
      | exact hr
      | (subst hr; rfl)
  intern_spec := by
    intro s sh o s' hinv h
    obtain ⟨hst, hx, hv, hf⟩ := store_intern hinv.store h
    refine ⟨⟨hst, by rw [hv]; exact hinv.args.imp (fun _ _ hr => hr.mono hx)⟩, ⟨hx, hv⟩, ?_⟩
    intro r hr
    have hf := hf r hr
    cases sh with
    | Bound i => exact found_raw (hf (.Bound i) rfl) rfl
    | Rigid _ => trivial
    | App a b =>
      intro ta tb ha hb
      exact found_raw (hf (.App a b) rfl) ⟨ta, tb, rfl, ha.mono hx, hb.mono hx⟩
    | Bind k a b =>
      cases k
      · intro ta tb ha hb
        exact found_raw (hf (.Pi a b) rfl) ⟨ta, tb, rfl, ha.mono hx, hb.mono hx⟩
      · intro ta tb ha hb
        exact found_raw (hf (.Lam a b) rfl) ⟨ta, tb, rfl, ha.mono hx, hb.mono hx⟩
    | Let a v b =>
      intro ta tv tb ha hv' hb
      exact found_raw (hf (.Let a v b) rfl) ⟨ta, tv, tb, rfl, ha.mono hx, hv'.mono hx, hb.mono hx⟩
    | Proj n i a =>
      intro ta ha
      exact found_raw (hf (.Proj n i a) rfl) ⟨ta, rfl, ha.mono hx⟩
  argCount_spec := by
    intro s n hinv h
    change scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument_count s = ok n at h
    unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument_count at h
    cases Result.ok_injective h
    rw [alloc.vec.Vec.len_val]
    exact hinv.args.length_eq
  arg_spec := by
    intro s i x hinv h
    have hx := store_argument h
    have hlt : i.val < s.values.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hx
      cases hx
    have hlen := hinv.args.length_eq
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_eq_getElem hlt] at hx
    cases Option.some.inj hx
    exact (List.forall₂_iff_get.mp hinv.args).2 _ hlt (by omega)
  cachedBlock_spec hinv hd h := cached_block_some hinv.store hinv.args hd h
  saveBlock_spec := by
    intro s e d r s' t hinv he hr h
    obtain ⟨hst, hn, hv⟩ := save_block_ok hinv.store hinv.args he hr h
    exact ⟨⟨hst, by rw [hn, hv]; exact hinv.args⟩, by rw [hn]; exact ArenaExtends.refl _, hv⟩
  cachedSubst_spec hinv he hv h := cached_subst_some hinv.store he hv h
  saveSubst_spec := by
    intro s e v d r s' te tv hinv he hv hr h
    obtain ⟨hst, hn, hvs⟩ := save_subst_ok hinv.store he hv hr h
    exact ⟨⟨hst, by rw [hn, hvs]; exact hinv.args⟩, by rw [hn]; exact ArenaExtends.refl _, hvs⟩

end Layered.Terms
