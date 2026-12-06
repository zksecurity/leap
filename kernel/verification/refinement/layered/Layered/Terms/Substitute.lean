import Layered.Terms.ScopeContract
import Layered.Terms.Spine
import LeapRefinement.Levels.Compare

/-!
# Substitution on Terms (`term.rs`: `subst`, `subst_at`, `subst_many`)

`Terms::subst_at e v d` replaces the loose index `d` of `e` by `v`, through
`scope_adapter::single` and `verified_scope_engine::subst` on the term store. `Terms::subst_many e
vs` replaces the loose indices of `e` by `vs` at once, the last value for index `0`, through
`scope_adapter::many` and `verified_scope_engine::block`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

variable {L : verified_arena.Arena level_ast.Univ}

theorem values_args {s : scope_backend.Storage} (h : ValuesOK s) :
    ∃ args, List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) s.values.val args := by
  have key : ∀ l : List U32, (∀ x ∈ l, ∃ r, RawTermDenotes (arenaCell s.nodes) x r) →
      ∃ args, List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) l args := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], .nil⟩
    | cons x l ih =>
      intro hl
      obtain ⟨r, hr⟩ := hl x (by simp)
      obtain ⟨rs, hrs⟩ := ih (fun y hy => hl y (by simp [hy]))
      exact ⟨r :: rs, .cons hr hrs⟩
  exact key _ h

/-- `Storage::single` (`scope_backend.rs:335-337`). -/
theorem storage_single_ok {s s' : scope_backend.Storage} {e v d : U32} {o : Option U32}
    {te tv : RawTerm} (hok : StoreOK L s) (he : RawTermDenotes (arenaCell s.nodes) e te)
    (hv : RawTermDenotes (arenaCell s.nodes) v tv)
    (h : scope_backend.Storage.single s e v d = ok (o, s')) :
    StoreOK L s' ∧ ArenaExtends s.nodes s'.nodes ∧ s'.values = s.values ∧
      ∀ r, o = some r → RawTermDenotes (arenaCell s'.nodes) r (te.substOne tv d.val) := by
  obtain ⟨args, hargs⟩ := values_args hok.values
  unfold scope_backend.Storage.single at h
  obtain ⟨hinv, hext, hr⟩ :=
    scope_engine_subst_sound (storeContract L args) v s e d o s' h te tv ⟨hok, hargs⟩ he hv
  have hinv' : ScopeInv L args s' := hinv
  have hext' : ArenaExtends s.nodes s'.nodes ∧ s'.values = s.values := hext
  exact ⟨hinv'.store, hext'.1, hext'.2, hr⟩

/-- `Terms::subst_at` (`term.rs:270-272`). -/
theorem terms_subst_at_ok {t t' : term.Terms} {e v d r : U32} {te tv : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (he : RawTermDenotes (arenaCell t.scope.nodes) e te)
    (hv : RawTermDenotes (arenaCell t.scope.nodes) v tv)
    (h : term.Terms.subst_at t e v d = ok (r, t')) :
    t' = { t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧
      RawTermDenotes (arenaCell t'.scope.nodes) r (te.substOne tv d.val) := by
  unfold term.Terms.subst_at term.scope_adapter.single at h
  obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hst, hx, _, hr⟩ := storage_single_ok hok he hv hs
  cases o with
  | none => simp [core.option.Option.expect] at hi
  | some r' =>
    simp only [core.option.Option.expect] at hi
    cases Result.ok_injective hi
    exact ⟨rfl, hst, hx, hr _ rfl⟩

/-- `Terms::subst` (`term.rs:263-265`). -/
theorem terms_subst_ok {t t' : term.Terms} {e v r : U32} {te tv : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (he : RawTermDenotes (arenaCell t.scope.nodes) e te)
    (hv : RawTermDenotes (arenaCell t.scope.nodes) v tv)
    (h : term.Terms.subst t e v = ok (r, t')) :
    t' = { t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧
      RawTermDenotes (arenaCell t'.scope.nodes) r (te.substOne tv 0) := by
  unfold term.Terms.subst at h
  exact terms_subst_at_ok hok he hv h

#print axioms terms_subst_ok

/-! ### Simultaneous substitution -/

theorem RawTerm.substBlock_nil : ∀ (t : RawTerm) (d : Nat), t.substBlock [] d = t
  | .bound i, d => by by_cases h : i < d <;> simp [RawTerm.substBlock, h]
  | .app f a, d => by simp only [RawTerm.substBlock, substBlock_nil f, substBlock_nil a]
  | .lam ty b, d => by simp only [RawTerm.substBlock, substBlock_nil ty, substBlock_nil b]
  | .pi ty b, d => by simp only [RawTerm.substBlock, substBlock_nil ty, substBlock_nil b]
  | .letE ty v b, d => by
    simp only [RawTerm.substBlock, substBlock_nil ty, substBlock_nil v, substBlock_nil b]
  | .proj _ _ x, d => by simp only [RawTerm.substBlock, substBlock_nil x]
  | .free _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl

/-- A term whose loose indices from depth `d` are at most `d` substitutes only the last argument. -/
theorem RawTerm.substBlock_last {args : List RawTerm} (hne : args ≠ []) :
    ∀ (t : RawTerm) (d : Nat), t.looseBound ≤ d + 1 →
      t.substBlock args d = t.substBlock [args.getLast hne] d
  | .bound i, d, h => by
    simp only [RawTerm.looseBound] at h
    by_cases hi : i < d
    · simp [RawTerm.substBlock, hi]
    · have hid : i = d := by omega
      subst hid
      have hpos : 0 < args.length := List.length_pos_of_ne_nil hne
      simp [RawTerm.substBlock, hpos, List.getLast_eq_getElem]
  | .app f a, d, h => by
    simp only [RawTerm.looseBound, Nat.max_le] at h
    simp only [RawTerm.substBlock, substBlock_last hne f d h.1, substBlock_last hne a d h.2]
  | .lam ty b, d, h => by
    simp only [RawTerm.looseBound, Nat.max_le] at h
    simp only [RawTerm.substBlock, substBlock_last hne ty d h.1, substBlock_last hne b (d + 1) (by omega)]
  | .pi ty b, d, h => by
    simp only [RawTerm.looseBound, Nat.max_le] at h
    simp only [RawTerm.substBlock, substBlock_last hne ty d h.1, substBlock_last hne b (d + 1) (by omega)]
  | .letE ty v b, d, h => by
    simp only [RawTerm.looseBound, Nat.max_le] at h
    simp only [RawTerm.substBlock, substBlock_last hne ty d h.1, substBlock_last hne v d h.2.1,
      substBlock_last hne b (d + 1) (by omega)]
  | .proj _ _ x, d, h => by
    simp only [RawTerm.looseBound] at h
    simp only [RawTerm.substBlock, substBlock_last hne x d h]
  | .free _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl

theorem forall2_getLast {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []),
      R (l1.getLast h1) (l2.getLast h2)
  | _, _, .nil, h1, _ => absurd rfl h1
  | _, _, .cons hab .nil, _, _ => by simpa using hab
  | _, _, .cons _ (.cons hcd t), _, _ => by
    simpa only [List.getLast_cons_cons] using forall2_getLast (.cons hcd t) (by simp) (by simp)

theorem forall2_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ x ∈ l1, ∃ y, R x y
  | _, _, .nil, _, hx => by cases hx
  | _, _, .cons hab t, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hab⟩
    · exact forall2_mem_left t x hx

theorem same_indices_loop_eq (a b : Slice U32) :
    ∀ (i : Usize) (r : Sum Unit Unit), verified_node_eq.same_indices_loop a b i = ok r → r = .inr () →
      a.val.length = b.val.length → ∀ j, i.val ≤ j → a.val[j]? = b.val[j]? := by
  partial_induct verified_node_eq.same_indices_loop
  intro loop ih i r h hr hlen j hj
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨y, hy, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; cases hr
    · rename_i hxy
      obtain ⟨i', hi', h⟩ := bind_eq_ok h
      have hi'v := usize_add_one hi'
      by_cases hji : j = i.val
      · subst hji
        rw [Leap.Refinement.Levels.slice_index_val hx, Leap.Refinement.Levels.slice_index_val hy,
          UScalar.eq_of_val_eq (by simpa using hxy : x.val = y.val)]
      · exact ih i' r h hr hlen j (by omega)
  · rename_i hge
    cases Result.ok_injective h
    have : a.val.length ≤ j := by simp [Slice.len] at hge; omega
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem same_indices_true {a b : Slice U32} (h : verified_node_eq.same_indices a b = ok true) :
    a.val = b.val := by
  unfold verified_node_eq.same_indices at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  · rename_i hlen
    have hl : a.val.length = b.val.length := by simpa [Slice.len] using hlen
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | inl _ => cases Result.ok_injective h
    | inr u =>
      exact List.ext_getElem? (same_indices_loop_eq a b 0#usize _ hr rfl hl · (Nat.zero_le _))

/-- `Storage::set_arguments` (`scope_backend.rs:328-334`). -/
theorem set_arguments_ok {s s' : scope_backend.Storage} {values : alloc.vec.Vec U32} (hok : StoreOK L s)
    (hv : ∀ x ∈ values.val, ∃ r, RawTermDenotes (arenaCell s.nodes) x r)
    (h : scope_backend.Storage.set_arguments s values = ok s') :
    StoreOK L s' ∧ s'.nodes = s.nodes ∧ s'.values.val = values.val := by
  unfold scope_backend.Storage.set_arguments at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨sl1, hsl1, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.as_slice at hsl hsl1
  cases Result.ok_injective hsl
  cases Result.ok_injective hsl1
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    cases Result.ok_injective h
    exact ⟨hok, rfl, same_indices_true hb⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨⟨hok.terms, ⟨hok.freeNames.sound, hok.freeNames.complete⟩, hok.abstracts, hok.substs,
      fun _ _ _ hh => absurd hh (cache_clear_empty hc), hv⟩, rfl, rfl⟩

/-- `Storage::many` (`scope_backend.rs`): simultaneous substitution of `values` from depth `0`. -/
theorem storage_many_ok {s s' : scope_backend.Storage} {e : U32} {values : alloc.vec.Vec U32}
    {o : Option U32} {t : RawTerm} {args : List RawTerm} (hok : StoreOK L s)
    (he : RawTermDenotes (arenaCell s.nodes) e t)
    (hv : List.Forall₂ (RawTermDenotes (arenaCell s.nodes)) values.val args)
    (h : scope_backend.Storage.many s e values = ok (o, s')) :
    StoreOK L s' ∧ ArenaExtends s.nodes s'.nodes ∧
      ∀ r, o = some r → RawTermDenotes (arenaCell s'.nodes) r (t.substBlock args 0) := by
  unfold scope_backend.Storage.many at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · rename_i hemp
    cases Result.ok_injective h
    have hnil : values.val = [] := by simpa using hemp
    rw [hnil] at hv
    cases hv
    refine ⟨hok, ArenaExtends.refl _, fun r hr => ?_⟩
    cases hr
    rw [RawTerm.substBlock_nil]
    exact he
  rename_i hne
  have hvne : values.val ≠ [] := by simpa using hne
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hmc := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hmc
  have hex := hok.terms.exact e m t hmc he
  simp only [scope_backend.Meta.impl.short_bound, bind_ok] at h
  have hmax : ∀ x : U16, x.val < 2 → x ≠ core.num.U16.MAX := fun x hx hm => by
    have := congrArg UScalar.val hm
    rw [u16max_val] at this
    omega
  by_cases h0 : m.short_bound = 0#u16
  · simp only [h0, ↓reduceIte] at h
    cases Result.ok_injective h
    have hl : t.looseBound = 0 := by
      rw [← hex.sbound (hmax _ (by rw [h0]; decide)), h0]; rfl
    refine ⟨hok, ArenaExtends.refl _, fun r hr => ?_⟩
    cases hr
    rw [RawTerm.substBlock_of_maxBound_le (by rw [RawTerm.maxBound_eq_looseBound, hl])]
    exact he
  simp only [h0, ↓reduceIte] at h
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  have hm1c := arena_index_cell hok.terms.metasWF hm1
  rw [cast_usize_val, hmc] at hm1c
  cases Option.some.inj hm1c
  have hargsne : args ≠ [] := fun hn =>
    hvne (List.eq_nil_of_length_eq_zero (by rw [hv.length_eq, hn]; rfl))
  by_cases h1 : m.short_bound = 1#u16
  · simp only [h1, ↓reduceIte] at h
    have hl : t.looseBound = 1 := by
      rw [← hex.sbound (hmax _ (by rw [h1]; decide)), h1]; rfl
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    obtain ⟨value, hvalue, h⟩ := bind_eq_ok h
    have hvx := Layered.Nbe.vec_index hvalue
    have hpos : 0 < values.val.length := List.length_pos_of_ne_nil hvne
    obtain ⟨z, hz, hzv⟩ := Leap.Refinement.Models.spec_exists
      (UScalar.sub_spec (x := alloc.vec.Vec.len values) (y := 1#usize)
        (by rw [alloc.vec.Vec.len_val]; simp; omega))
    rw [hz] at hi5
    cases Result.ok_injective hi5
    rw [hzv.1, alloc.vec.Vec.len_val] at hvx
    have hvl : values.val.getLast hvne = value := by
      rw [List.getLast_eq_getElem]
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hvx
      simpa using hget
    have hlast : RawTermDenotes (arenaCell s.nodes) value (args.getLast hargsne) :=
      hvl ▸ forall2_getLast hv hvne hargsne
    obtain ⟨hst, hx, _, hr⟩ := storage_single_ok hok he hlast h
    refine ⟨hst, hx, fun r hr' => ?_⟩
    rw [RawTerm.substBlock_last hargsne t 0 (by omega)]
    exact hr r hr'
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hn1, hv1⟩ := set_arguments_ok hok (fun x hx => by
      exact forall2_mem_left hv x hx) hs1
    have hargs1 : List.Forall₂ (RawTermDenotes (arenaCell s1.nodes)) s1.values.val args := by
      rw [hv1, hn1]; exact hv
    obtain ⟨hinv, hext, hres⟩ := scope_engine_block_sound (storeContract L args) s1 e 0#u32 o s' h t
      ⟨hok1, hargs1⟩ (show RawTermDenotes (arenaCell s1.nodes) e t by rw [hn1]; exact he)
    have hinv' : ScopeInv L args s' := hinv
    have hext' : ArenaExtends s1.nodes s'.nodes ∧ s'.values = s1.values := hext
    refine ⟨hinv'.store, by rw [← hn1]; exact hext'.1, fun r hr => ?_⟩
    exact hres r hr

/-- `Terms::subst_many` (`term.rs:267-269`). -/
theorem terms_subst_many_ok {t t' : term.Terms} {e r : U32} {values : Slice U32} {te : RawTerm}
    {args : List RawTerm} (hok : StoreOK t.u.levels t.scope)
    (he : RawTermDenotes (arenaCell t.scope.nodes) e te)
    (hv : List.Forall₂ (RawTermDenotes (arenaCell t.scope.nodes)) values.val args)
    (h : term.Terms.subst_many t e values = ok (r, t')) :
    t' = { t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧
      ArenaExtends t.scope.nodes t'.scope.nodes ∧
      RawTermDenotes (arenaCell t'.scope.nodes) r (te.substBlock args 0) := by
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · rename_i hone
    obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
    have hv0' := Leap.Refinement.Levels.slice_index_val hv0
    have hlen : values.val.length = 1 := by simpa [Slice.len] using congrArg UScalar.val hone
    obtain ⟨x, hx⟩ : ∃ x, values.val = [x] := by
      match hvs : values.val, hlen with
      | [x], _ => exact ⟨x, rfl⟩
    rw [hx] at hv hv0'
    cases hv with
    | cons hx0 hnil =>
      cases hnil
      cases Option.some.inj hv0'
      exact terms_subst_at_ok hok he hx0 (by unfold term.Terms.subst_at; exact h)
  · obtain ⟨v, hvv, h⟩ := bind_eq_ok h
    have hvval : v.val = values.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 values (fun _ _ => rfl)
      rw [hvv, WP.spec_ok] at hsp
      rw [hsp]; rfl
    obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hst, hx, hr⟩ := storage_many_ok hok he (by rw [hvval]; exact hv) hs
    cases o with
    | none => simp [core.option.Option.expect] at hi
    | some r' =>
      simp only [core.option.Option.expect] at hi
      cases Result.ok_injective hi
      exact ⟨rfl, hst, hx, hr _ rfl⟩

#print axioms terms_subst_many_ok

end Layered.Terms
