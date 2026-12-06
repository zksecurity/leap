import Layered.Terms.Store

/-!
# Abstracting a Free Variable (`verified_scope_engine::close_atom`, `Terms::abstract_free`)

On a store satisfying `StoreOK`, `close_atom e target d` with `target` the cell of free variable
`v` returns a handle decoding to `raw.close v d`, keeping the invariant.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

variable {L : verified_arena.Arena level_ast.Univ}

local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

theorem RawTerm.close_of_freeBound_le {v : U32} :
    ∀ {t : RawTerm} (d : Nat), t.freeBound ≤ v.val → t.close v d = t
  | .free w, _, h => by
    simp only [RawTerm.freeBound] at h
    have : w ≠ v := fun hw => by subst hw; omega
    simp [RawTerm.close, this]
  | .app f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le d (by omega : a.freeBound ≤ v.val)]
  | .lam f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .pi f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .letE f x a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le d (by omega : x.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .proj n i s, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d h]
  | .bound _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl

theorem may_contain_false {s : scope_backend.Storage} {e target v : U32} (hok : StoreOK L s)
    (ht : arenaCell s.nodes target.val = some (.Free v))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom s e target =
      ok false) (d : Nat) :
    ∀ raw, RawTermDenotes (arenaCell s.nodes) e raw → raw.close v d = raw := by
  intro raw hraw
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoEq := arena_try_get ho hok.terms.nodesWF
  rw [cast_usize_val, ht] at hoEq
  subst hoEq
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hmc := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hmc
  have hle : ¬ (m.free > v) := by simpa using Result.ok_injective h
  have hf := hok.terms.free e m raw hmc hraw
  apply RawTerm.close_of_freeBound_le
  have : m.free.val ≤ v.val := by
    have := hle; simp only [gt_iff_lt, not_lt] at this; exact this
  omega

theorem cached_abstract_some {s : scope_backend.Storage} {e target d r v : U32} (hok : StoreOK L s)
    (ht : arenaCell s.nodes target.val = some (.Free v))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_abstract s e target d =
      ok (some r)) :
    ∀ raw, RawTermDenotes (arenaCell s.nodes) e raw →
      RawTermDenotes (arenaCell s.nodes) r (raw.close v d.val) := by
  intro raw hraw
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_abstract at h
  obtain ⟨v', raw', h1, h2, h3⟩ := hok.abstracts e target d r (cache_get_some h)
  rw [ht] at h1
  cases h1
  rw [hraw.functional h2]
  exact h3

theorem save_abstract_ok {s s' : scope_backend.Storage} {e target d r v : U32} {raw : RawTerm}
    (hok : StoreOK L s) (ht : arenaCell s.nodes target.val = some (.Free v))
    (he : RawTermDenotes (arenaCell s.nodes) e raw)
    (hr : RawTermDenotes (arenaCell s.nodes) r (raw.close v d.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target d r =
      ok s') : StoreOK L s' ∧ s'.nodes = s.nodes := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨⟨hok.terms, ⟨hok.freeNames.sound, hok.freeNames.complete⟩, ?_, hok.substs, hok.blocks, hok.values⟩, rfl⟩
  intro e' t' d' r' hh
  rcases cache_insert_has hc hh with ⟨rfl, rfl, rfl, rfl⟩ | hold
  · exact ⟨v, raw, ht, he, hr⟩
  · exact hok.abstracts e' t' d' r' hold

/-- `intern` of a non-rigid shape builds the node through `Storage::node`. -/
theorem make_node_levels {sh : scope_store.Shape} {node : expr_ast.Node} {P : U32 → Prop}
    (h : scope_backend.make_node sh = ok (some node)) : NodeLevelsOK P node := by
  unfold scope_backend.make_node at h
  split at h <;> (try split at h) <;> cases Result.ok_injective h <;> trivial

theorem intern_ok {s s' : scope_backend.Storage} {sh : scope_store.Shape} {r : U32}
    {node : expr_ast.Node} {raw : RawTerm} (hok : StoreOK L s)
    (hmk : scope_backend.make_node sh = ok (some node))
    (hraw : RawOfNode (arenaCell s.nodes) node raw)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok (some r, s')) :
    StoreOK L s' ∧ ArenaExtends s.nodes s'.nodes ∧ RawTermDenotes (arenaCell s'.nodes) r raw := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  split at h
  · simp [scope_backend.make_node] at hmk
  · rw [hmk] at h
    simp only [bind_ok] at h
    obtain ⟨hst, hx⟩ := storage_node_store_ok hok (fun _ => make_node_levels hmk) (make_node_levels hmk) h
    obtain ⟨_, _, hf, -⟩ := storage_node_spec hok.terms.wf h
    exact ⟨hst, hx, found_raw hf (hraw.mono hx)⟩

theorem shape_cell {s : scope_backend.Storage} {e : U32} {sh : scope_store.Shape} (hok : StoreOK L s)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape s e = ok sh) :
    ∃ n, arenaCell s.nodes e.val = some n ∧ verified_metadata.shape n e = ok sh := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape at h
  simp only [lift, bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have := arena_index_cell hok.terms.nodesWF hn
  rw [cast_usize_val] at this
  exact ⟨n, this, h⟩

/-- A cell whose shape is rigid holds a leaf; abstracting a variable other than its own keeps it. -/
theorem rigid_close {nodes : Nat → Option expr_ast.Node} {e v : U32} {n : expr_ast.Node}
    {raw : RawTerm} (d : Nat) (hshape : verified_metadata.shape n e = ok (.Rigid e))
    (hcell : nodes e.val = some n) (hraw : RawTermDenotes nodes e raw)
    (hne : n ≠ .Free v) : raw.close v d = raw := by
  have hr := raw_inv hcell hraw
  cases n <;> simp [verified_metadata.shape] at hshape <;> simp only [RawOfNode] at hr <;> subst hr
  all_goals first
    | rfl
    | (rename_i w
       have : w ≠ v := fun hw => hne (by rw [hw])
       simp [RawTerm.close, this])

/-- The node behind each shape of `verified_metadata::shape`. -/
def ShapeOf (n : expr_ast.Node) (e : U32) : scope_store.Shape → Prop
  | .Bound i => n = .Bound i
  | .Rigid k => k = e ∧ verified_metadata.shape n e = ok (.Rigid e)
  | .App a b => n = .App a b
  | .Bind k a b => if k then n = .Lam a b else n = .Pi a b
  | .Let a x b => n = .Let a x b
  | .Proj x y a => n = .Proj x y a

theorem meta_shape_inv {n : expr_ast.Node} {e : U32} {sh : scope_store.Shape}
    (h : verified_metadata.shape n e = ok sh) : ShapeOf n e sh := by
  cases n <;> simp only [verified_metadata.shape] at h <;> cases Result.ok_injective h <;>
    simp [ShapeOf, verified_metadata.shape]

/-- A storage operation returning no handle leaves the storage unchanged. -/
theorem free_variable_none {s s' : scope_backend.Storage} {var : U32}
    (h : scope_backend.Storage.free_variable s var = ok (none, s')) : s' = s := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  cases sm with
  | inr p =>
    have hp : p = (o, s) := by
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
    subst hp
    cases Result.ok_injective h; rfl
  | inl _ =>
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨len, _, h⟩ := bind_eq_ok h
      obtain ⟨o2, _, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h; rfl
      | some _ =>
        iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
    · cases Result.ok_injective h; rfl

theorem storage_node_none {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    (h : scope_backend.Storage.node s node leaf uh = ok (none, s')) : s' = s := by
  unfold scope_backend.Storage.node at h
  split at h
  · exact free_variable_none h
  · obtain ⟨len, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        split at hsm
        · obtain ⟨ib, _, hsm⟩ := bind_eq_ok hsm
          obtain ⟨o, _, hsm⟩ := bind_eq_ok hsm
          cases o with
          | none => cases Result.ok_injective hsm
          | some _ => cases Result.ok_injective hsm
        · cases Result.ok_injective hsm
      | inl _ =>
        obtain ⟨o, _, h⟩ := bind_eq_ok h
        cases o with
        | none => cases Result.ok_injective h; rfl
        | some val =>
          obtain ⟨o1, _, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h; rfl
          | some m =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            split at h
            · iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
            · cases Result.ok_injective h
    · cases Result.ok_injective h; rfl

theorem intern_none {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = ok (none, s')) :
    s' = s := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none => cases Result.ok_injective h; rfl
    | some _ =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      split at h
      · cases Result.ok_injective h
      · cases Result.ok_injective h; rfl
  · obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none => cases Result.ok_injective h; rfl
    | some _ => exact storage_node_none h

/-- What the rebuild step of `close_atom` establishes for its outcome. -/
@[reducible] def CloseStep (L : verified_arena.Arena level_ast.Univ) (v depth : U32) (store : scope_backend.Storage) (e : U32) :
    _root_.Sum (scope_backend.Storage × scope_store.Shape) (Option U32 × scope_backend.Storage) →
      Prop
  | .inr p => StoreOK L p.2 ∧ ArenaExtends store.nodes p.2.nodes ∧
      ∀ r, p.1 = some r → ∀ raw, RawTermDenotes (arenaCell store.nodes) e raw →
        RawTermDenotes (arenaCell p.2.nodes) r (raw.close v depth.val)
  | .inl p => StoreOK L p.1 ∧ ArenaExtends store.nodes p.1.nodes ∧
      ∀ raw, RawTermDenotes (arenaCell store.nodes) e raw → ∃ node,
        scope_backend.make_node p.2 = ok (some node) ∧
        RawOfNode (arenaCell p.1.nodes) node (raw.close v depth.val)

theorem close_atom_ok (target v : U32) :
    ∀ (store : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom SI store e target depth = ok out →
      StoreOK L store → arenaCell store.nodes target.val = some (.Free v) →
      StoreOK L out.2 ∧ ArenaExtends store.nodes out.2.nodes ∧
        ∀ r, out.1 = some r → ∀ raw, RawTermDenotes (arenaCell store.nodes) e raw →
          RawTermDenotes (arenaCell out.2.nodes) r (raw.close v depth.val) := by
  partial_induct verified_scope_engine.close_atom
  intro loop ih store e depth out h hok ht
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    cases Result.ok_injective h
    refine ⟨hok, ArenaExtends.refl _, fun r hr raw hraw => ?_⟩
    cases hr
    rw [may_contain_false hok ht hb depth.val raw hraw]
    exact hraw
  | true =>
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some r0 =>
      cases Result.ok_injective h
      exact ⟨hok, ArenaExtends.refl _, fun r hr raw hraw => by
        cases hr; exact cached_abstract_some hok ht ho raw hraw⟩
    | none =>
      obtain ⟨sh, hsh, h⟩ := bind_eq_ok h
      obtain ⟨n, hcell, hshape⟩ := shape_cell hok hsh
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      -- What the rebuild step establishes.
      have key : CloseStep L v depth store e sm := by
        have hn := meta_shape_inv hshape
        split at hsm
        · -- Bound
          rename_i i
          cases Result.ok_injective hsm
          simp only [ShapeOf] at hn
          subst hn
          refine ⟨hok, ArenaExtends.refl _, fun r hr raw hraw => ?_⟩
          cases hr
          have := raw_inv hcell hraw
          simp only [RawOfNode] at this
          subst this
          exact hraw
        · -- Rigid
          rename_i token
          simp only [ShapeOf] at hn
          obtain ⟨htok, hrig⟩ := hn
          subst token
          split at hsm
          · rename_i hne
            cases Result.ok_injective hsm
            refine ⟨hok, ArenaExtends.refl _, fun r hr raw hraw => ?_⟩
            cases hr
            rw [rigid_close depth.val hrig hcell hraw ?_]
            · exact hraw
            · intro hfree
              rw [hfree] at hcell
              have := hok.freeNames.unique hcell ht
              subst this
              simp at hne
          · rename_i heq
            have het : e = target := UScalar.eq_of_val_eq (by simpa using heq)
            subst het
            cases Result.ok_injective hsm
            refine ⟨hok, ArenaExtends.refl _, fun raw hraw => ⟨.Bound depth, rfl, ?_⟩⟩
            have := raw_inv ht hraw
            simp only [RawOfNode] at this
            subst this
            simp [RawOfNode, RawTerm.close]
        · -- App
          rename_i a b
          simp only [ShapeOf] at hn
          subst hn
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          obtain ⟨hst1, hx1, hr1⟩ := ih _ _ _ _ h1 hok ht
          cases o1 with
          | none => cases Result.ok_injective hsm; exact ⟨hst1, hx1, fun r hr => by cases hr⟩
          | some va =>
            obtain ⟨⟨o2, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
            obtain ⟨hst2, hx2, hr2⟩ := ih _ _ _ _ h2 hst1 (hx1 _ _ ht)
            cases o2 with
            | none =>
              cases Result.ok_injective hsm; exact ⟨hst2, hx1.trans hx2, fun r hr => by cases hr⟩
            | some vb =>
              cases Result.ok_injective hsm
              refine ⟨hst2, hx1.trans hx2, fun raw hraw => ⟨.App va vb, rfl, ?_⟩⟩
              obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw
              exact ⟨_, _, rfl, (hr1 va rfl ra ha).mono hx2, hr2 vb rfl rb (hb.mono hx1)⟩
        · -- Bind
          rename_i k a b
          obtain ⟨o1, ho1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => cases Result.ok_injective hsm; exact ⟨hok, ArenaExtends.refl _, fun r hr => by cases hr⟩
          | some val =>
            have hval : val.val = depth.val + 1 := by
              have := U32.checked_add_bv_spec depth 1#u32
              simp only [lift] at ho1
              rw [Result.ok_injective ho1] at this
              exact this.2.1
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            obtain ⟨hst1, hx1, hr1⟩ := ih _ _ _ _ h1 hok ht
            cases o2 with
            | none => cases Result.ok_injective hsm; exact ⟨hst1, hx1, fun r hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              obtain ⟨hst2, hx2, hr2⟩ := ih _ _ _ _ h2 hst1 (hx1 _ _ ht)
              cases o3 with
              | none =>
                cases Result.ok_injective hsm; exact ⟨hst2, hx1.trans hx2, fun r hr => by cases hr⟩
              | some vb =>
                cases Result.ok_injective hsm
                refine ⟨hst2, hx1.trans hx2, fun raw hraw => ?_⟩
                cases k with
                | true =>
                  simp only [ShapeOf, ↓reduceIte] at hn
                  subst hn
                  refine ⟨.Lam va vb, rfl, ?_⟩
                  obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw
                  have := hr2 vb rfl rb (hb.mono hx1)
                  rw [hval] at this
                  exact ⟨_, _, rfl, (hr1 va rfl ra ha).mono hx2, this⟩
                | false =>
                  simp only [ShapeOf, Bool.false_eq_true, ↓reduceIte] at hn
                  subst hn
                  refine ⟨.Pi va vb, rfl, ?_⟩
                  obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw
                  have := hr2 vb rfl rb (hb.mono hx1)
                  rw [hval] at this
                  exact ⟨_, _, rfl, (hr1 va rfl ra ha).mono hx2, this⟩
        · -- Let
          rename_i a x b
          simp only [ShapeOf] at hn
          subst hn
          obtain ⟨o1, ho1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => cases Result.ok_injective hsm; exact ⟨hok, ArenaExtends.refl _, fun r hr => by cases hr⟩
          | some val =>
            have hval : val.val = depth.val + 1 := by
              have := U32.checked_add_bv_spec depth 1#u32
              simp only [lift] at ho1
              rw [Result.ok_injective ho1] at this
              exact this.2.1
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            obtain ⟨hst1, hx1, hr1⟩ := ih _ _ _ _ h1 hok ht
            cases o2 with
            | none => cases Result.ok_injective hsm; exact ⟨hst1, hx1, fun r hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              obtain ⟨hst2, hx2, hr2⟩ := ih _ _ _ _ h2 hst1 (hx1 _ _ ht)
              cases o3 with
              | none =>
                cases Result.ok_injective hsm; exact ⟨hst2, hx1.trans hx2, fun r hr => by cases hr⟩
              | some vx =>
                obtain ⟨⟨o4, st3⟩, h3, hsm⟩ := bind_eq_ok hsm
                obtain ⟨hst3, hx3, hr3⟩ := ih _ _ _ _ h3 hst2 (hx2 _ _ (hx1 _ _ ht))
                cases o4 with
                | none =>
                  cases Result.ok_injective hsm
                  exact ⟨hst3, (hx1.trans hx2).trans hx3, fun r hr => by cases hr⟩
                | some vb =>
                  cases Result.ok_injective hsm
                  refine ⟨hst3, (hx1.trans hx2).trans hx3, fun raw hraw => ⟨.Let va vx vb, rfl, ?_⟩⟩
                  obtain ⟨ra, rx, rb, rfl, ha, hxr, hb⟩ := raw_inv hcell hraw
                  have := hr3 vb rfl rb ((hb.mono hx1).mono hx2)
                  rw [hval] at this
                  exact ⟨_, _, _, rfl, ((hr1 va rfl ra ha).mono hx2).mono hx3,
                    (hr2 vx rfl rx (hxr.mono hx1)).mono hx3, this⟩
        · -- Proj
          rename_i pn pi a
          simp only [ShapeOf] at hn
          subst hn
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          obtain ⟨hst1, hx1, hr1⟩ := ih _ _ _ _ h1 hok ht
          cases o1 with
          | none => cases Result.ok_injective hsm; exact ⟨hst1, hx1, fun r hr => by cases hr⟩
          | some va =>
            cases Result.ok_injective hsm
            refine ⟨hst1, hx1, fun raw hraw => ⟨.Proj pn pi va, rfl, ?_⟩⟩
            obtain ⟨ra, rfl, ha⟩ := raw_inv hcell hraw
            exact ⟨_, rfl, hr1 va rfl ra ha⟩
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        exact key
      | inl p =>
        obtain ⟨st1, rebuilt⟩ := p
        obtain ⟨hst1, hx1, hrb⟩ := key
        obtain ⟨⟨o1, st2⟩, hint, h⟩ := bind_eq_ok h
        cases o1 with
        | none =>
          cases Result.ok_injective h
          have := intern_none hint
          subst this
          exact ⟨hst1, hx1, fun r hr => by cases hr⟩
        | some val =>
          obtain ⟨st3, hsave, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hlt : e.val < arenaLen store.nodes := arenaCell_some_lt hok.terms.nodesWF hcell
          obtain ⟨raw, hraw⟩ := hok.terms.decodes e hlt
          obtain ⟨node, hmk, hrn⟩ := hrb raw hraw
          obtain ⟨hst2, hx2, hr2⟩ := intern_ok hst1 hmk hrn hint
          have hx12 := hx1.trans hx2
          obtain ⟨hst3, hn3⟩ := save_abstract_ok hst2 (hx12 _ _ ht) (hraw.mono hx12) hr2 hsave
          refine ⟨hst3, by rw [hn3]; exact hx12, fun r hr raw' hraw' => ?_⟩
          cases hr
          rw [hn3, hraw'.functional hraw]
          exact hr2

#print axioms close_atom_ok

end Layered.Terms
