import Layered.Check.HasOcc
import Layered.Check.Instantiate
import Layered.Check.Iter

/-!
# Universe Scope of a Term (`inductive.rs:85-117`)

`inductive::params_within` walks the polymorphic part of a term and checks every level it mentions with
`verified_level_scope::allowed`; a term it accepts mentions only levels that read over the given
parameters. Monomorphic subterms mention only closed levels, which read over any parameters.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe

namespace Layered.Check

/-- `verified_level_scope::allowed`: an allowed level reads over the parameters. -/
theorem level_scope_allowed_denotes {source : verified_arena.Arena level_ast.Univ} {params : Slice U32}
    (hnd : params.val.Nodup) (hw : InMemoryArenaWF source) :
    ∀ {idx : U32}, verified_level_scope.allowed source idx params = ok true →
      ∃ r, RawUnivDenotes (arenaCell source) params.val hnd idx r := by
  partial_induct verified_level_scope.allowed
  intro loop ih idx h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoEq : o = arenaCell source idx.val := by
    have h1 := arena_try_get ho hw
    rw [cast_usize_val] at h1
    exact h1
  subst hoEq
  cases hcell : arenaCell source idx.val with
  | none => rw [hcell] at h; cases Result.ok_injective h
  | some node =>
    rw [hcell] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases node with
    | Zero => exact ⟨.zero, .zero hcell⟩
    | Param nm =>
      simp only at hs
      obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have hbT : b = true := Result.ok_injective h
      subst hbT
      have hmem : nm ∈ params.val := by simpa using contains_val hb
      obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hmem
      exact ⟨.param ⟨i, hi⟩, .param hcell hp⟩
    | Succ a =>
      simp only at hs
      split at hs
      · obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hbT : b = true := Result.ok_injective h
        subst hbT
        obtain ⟨r, hr⟩ := ih hb
        exact ⟨.succ r, .succ hcell hr⟩
      · cases Result.ok_injective hs
        cases Result.ok_injective h
    | Max a b =>
      cases Result.ok_injective hs
      change (if a < idx then if b < idx then (do let b1 ← loop a; if b1 = true then loop b else ok false)
        else ok false else ok false) = ok true at h
      by_cases ha : a < idx
      · by_cases hb : b < idx
        · simp only [ha, hb, ↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          cases b1
          · simp at h
          · simp only [↓reduceIte] at h
            obtain ⟨ra, hra⟩ := ih hb1
            obtain ⟨rb, hrb⟩ := ih h
            exact ⟨.max ra rb, .max hcell hra hrb⟩
        · simp only [ha, hb, ↓reduceIte] at h
          cases Result.ok_injective h
      · simp only [ha, ↓reduceIte] at h
        cases Result.ok_injective h
    | IMax a b =>
      cases Result.ok_injective hs
      change (if a < idx then if b < idx then (do let b1 ← loop a; if b1 = true then loop b else ok false)
        else ok false else ok false) = ok true at h
      by_cases ha : a < idx
      · by_cases hb : b < idx
        · simp only [ha, hb, ↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          cases b1
          · simp at h
          · simp only [↓reduceIte] at h
            obtain ⟨ra, hra⟩ := ih hb1
            obtain ⟨rb, hrb⟩ := ih h
            exact ⟨.imax ra rb, .imax hcell hra hrb⟩
        · simp only [ha, hb, ↓reduceIte] at h
          cases Result.ok_injective h
      · simp only [ha, ↓reduceIte] at h
        cases Result.ok_injective h

/-- A level without parameters reads over any parameters. -/
theorem levelClosedA_denotes {levels : Nat → Option level_ast.Univ} {ps : List U32} {hnd : ps.Nodup}
    {l : U32} (h : LevelClosedA levels l) : ∃ r, RawUnivDenotes levels ps hnd l r := by
  induction h with
  | zero hc => exact ⟨_, .zero hc⟩
  | succ hc _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨_, .succ hc hr⟩
  | max hc _ _ iha ihb =>
    obtain ⟨ra, hra⟩ := iha
    obtain ⟨rb, hrb⟩ := ihb
    exact ⟨_, .max hc hra hrb⟩
  | imax hc _ _ iha ihb =>
    obtain ⟨ra, hra⟩ := iha
    obtain ⟨rb, hrb⟩ := ihb
    exact ⟨_, .imax hc hra hrb⟩

/-- A level reads over the parameters `ps`. -/
def InScope (levels : Nat → Option level_ast.Univ) (ps : List U32) (hnd : ps.Nodup) (l : U32) : Prop :=
  ∃ u, UnivDenotes levels ps hnd l u

/-- The term at `x` is monomorphic. -/
def NonPoly (t : term.Terms) (x : U32) : Prop :=
  ∃ m, arenaCell t.scope.«meta» x.val = some m ∧ m.polymorphic = false

/-- The walk's invariant: every seen node's own levels satisfy `P`, and its children are seen, still to
visit, or monomorphic. -/
def PWalkOK (t : term.Terms) (P : U32 → Prop)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : List U32) : Prop :=
  ∀ x, SetMem seen x → ∃ n, arenaCell t.scope.nodes x.val = some n ∧ NodeLevelsOK P n ∧
    ∀ c ∈ nodeChildren n, SetMem seen c ∨ c ∈ todo ∨ NonPoly t c

/-- A set of nodes each monomorphic, or with its own levels satisfying `P` and its children in the set. -/
def ScopeClosed (t : term.Terms) (P : U32 → Prop) (F : U32 → Prop) : Prop :=
  ∀ x, F x → NonPoly t x ∨ ∃ n, arenaCell t.scope.nodes x.val = some n ∧ NodeLevelsOK P n ∧
    ∀ c ∈ nodeChildren n, F c

theorem scopeClosed_levelsOK {t : term.Terms} {P : U32 → Prop} {F : U32 → Prop}
    (hok : StoreOK t.u.levels t.scope) (hP : ∀ l, LevelClosedA (arenaCell t.u.levels) l → P l)
    (hF : ScopeClosed t P F) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes (arenaCell t.scope.nodes) x raw → F x → raw.LevelsOK P := by
  have key : ∀ {x : U32} {raw : RawTerm}, RawTermDenotes (arenaCell t.scope.nodes) x raw → NonPoly t x →
      raw.LevelsOK P := fun {x} {raw} hr ⟨m, hm, hpm⟩ =>
    RawTerm.LevelsOK.mono hP raw (hok.terms.poly x m raw hm hr hpm)
  intro x raw hr
  induction hr with
  | bound hc => exact fun _ => trivial
  | free hc => exact fun _ => trivial
  | natLit hc => exact fun _ => trivial
  | strLit hc => exact fun _ => trivial
  | sort hc =>
    intro hx
    rcases hF _ hx with hnp | ⟨n, hn, hcl, -⟩
    · exact key (.sort hc) hnp
    · rw [hc] at hn; cases hn; exact hcl
  | const hc =>
    intro hx
    rcases hF _ hx with hnp | ⟨n, hn, hcl, -⟩
    · exact key (.const hc) hnp
    · rw [hc] at hn; cases hn; exact hcl
  | app hc h1 h2 ih1 ih2 =>
    intro hx
    rcases hF _ hx with hnp | ⟨n, hn, -, hch⟩
    · exact key (.app hc h1 h2) hnp
    · rw [hc] at hn; cases hn
      exact ⟨ih1 (hch _ (by simp [nodeChildren])), ih2 (hch _ (by simp [nodeChildren]))⟩
  | lam hc h1 h2 ih1 ih2 =>
    intro hx
    rcases hF _ hx with hnp | ⟨n, hn, -, hch⟩
    · exact key (.lam hc h1 h2) hnp
    · rw [hc] at hn; cases hn
      exact ⟨ih1 (hch _ (by simp [nodeChildren])), ih2 (hch _ (by simp [nodeChildren]))⟩
  | pi hc h1 h2 ih1 ih2 =>
    intro hx
    rcases hF _ hx with hnp | ⟨n, hn, -, hch⟩
    · exact key (.pi hc h1 h2) hnp
    · rw [hc] at hn; cases hn
      exact ⟨ih1 (hch _ (by simp [nodeChildren])), ih2 (hch _ (by simp [nodeChildren]))⟩
  | letE hc h1 h2 h3 ih1 ih2 ih3 =>
    intro hx
    rcases hF _ hx with hnp | ⟨n, hn, -, hch⟩
    · exact key (.letE hc h1 h2 h3) hnp
    · rw [hc] at hn; cases hn
      exact ⟨ih1 (hch _ (by simp [nodeChildren])), ih2 (hch _ (by simp [nodeChildren])),
        ih3 (hch _ (by simp [nodeChildren]))⟩
  | proj hc h1 ih =>
    intro hx
    rcases hF _ hx with hnp | ⟨n, hn, -, hch⟩
    · exact key (.proj hc h1) hnp
    · rw [hc] at hn; cases hn
      exact ih (hch _ (by simp [nodeChildren]))

theorem allowed_inScope {t : term.Terms} {ps : Slice U32} (hnd : ps.val.Nodup) (hlw : LevelArenaWF t.u.levels)
    {l : U32} {b : Bool} (h : term.Universes.level_allowed t.u l ps = ok b) (hb : b = true) :
    InScope (arenaCell t.u.levels) ps.val hnd l := by
  subst hb
  unfold term.Universes.level_allowed at h
  obtain ⟨r, hr⟩ := level_scope_allowed_denotes hnd hlw.mem h
  exact ⟨_, r, hr, rfl⟩

theorem const_allowed {t : term.Terms} {ps : Slice U32} (hnd : ps.val.Nodup) (hlw : LevelArenaWF t.u.levels)
    {us : expr_ast.universe_args.UniverseArgs} {s2 : Slice U32} {i2 i' : core.slice.iter.Iter U32}
    (hs2 : expr_ast.universe_args.UniverseArgs.as_slice us = ok s2) (hi : core.slice.Slice.iter s2 = ok i2)
    {b : Bool} (ha : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      inductive.params_within.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool i2 (t, ps) = ok (b, i'))
    (hb : ¬b = true) :
    ∀ l ∈ UniverseArgs.toList us, InScope (arenaCell t.u.levels) ps.val hnd l := by
  have hbf : b = false := by simpa using hb
  subst hbf
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  have hall := any_false (Q := fun l => InScope (arenaCell t.u.levels) ps.val hnd l) (p0 := (t, ps)) slice_pops
    (fun x b p' hx => by
      simp only [inductive.params_within.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at hx
      obtain ⟨b0, hb0, hx⟩ := bind_eq_ok hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
      exact ⟨rfl, fun hb => allowed_inScope hnd hlw hb0 (by simpa using hb)⟩) _ _ _ ha rfl
  intro l hl
  rw [← universe_args_slice hs2] at hl
  exact hall l (by simpa [sliceRest] using hl)

theorem params_within_loop_ok (ps : Slice U32) (hnd : ps.val.Nodup) :
    ∀ (todo : alloc.vec.Vec U32) (t : term.Terms)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) (r : Bool),
      inductive.params_within_loop ps todo t seen = ok r → r = true →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels →
      PWalkOK t (InScope (arenaCell t.u.levels) ps.val hnd) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧ (∀ x, NonPoly t x → F x) ∧
        ScopeClosed t (InScope (arenaCell t.u.levels) ps.val hnd) F := by
  partial_induct inductive.params_within_loop
  intro loop ih todo t seen r h hr hok hlw hinv
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases vec_pop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, hsplit⟩
  · refine ⟨fun x => SetMem seen x ∨ NonPoly t x, fun _ h => .inl h, by simp [hnil], fun _ h => .inr h,
      fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨n, hn, hc, hch⟩ := hinv x hx
      refine .inr ⟨n, hn, hc, fun c hc' => ?_⟩
      rcases hch c hc' with h1 | h1 | h1
      · exact .inl h1
      · simp [hnil] at h1
      · exact .inr h1
    · exact .inl hx
  dsimp only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hmc := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hmc
  have finish : ∀ (todo2 : alloc.vec.Vec U32)
      (seen2 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      loop todo2 t seen2 = ok r → (∀ x, SetMem seen x → SetMem seen2 x) →
      PWalkOK t (InScope (arenaCell t.u.levels) ps.val hnd) seen2 todo2.val →
      (∀ x ∈ todo1.val, x ∈ todo2.val) → (SetMem seen2 e ∨ NonPoly t e) →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧ (∀ x, NonPoly t x → F x) ∧
        ScopeClosed t (InScope (arenaCell t.u.levels) ps.val hnd) F := by
    intro todo2 seen2 hl hsub hw2 htodo he
    obtain ⟨F, hF1, hF2, hF3, hF4⟩ := ih _ _ _ _ hl hr hok hlw hw2
    refine ⟨F, fun x hx => hF1 x (hsub x hx), fun x hx => ?_, hF3, hF4⟩
    rw [hsplit] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hF2 x (htodo x hx)
    · rw [List.mem_singleton] at hx
      subst hx
      rcases he with he | he
      · exact hF1 _ he
      · exact hF3 _ he
  have keep : (SetMem seen e ∨ NonPoly t e) →
      PWalkOK t (InScope (arenaCell t.u.levels) ps.val hnd) seen todo1.val := by
    intro he x hx
    obtain ⟨n, hn, hc, hch⟩ := hinv x hx
    refine ⟨n, hn, hc, fun c hc' => ?_⟩
    rcases hch c hc' with h1 | h1 | h1
    · exact .inl h1
    · rw [hsplit] at h1
      rcases List.mem_append.mp h1 with h2 | h2
      · exact .inr (.inl h2)
      · rw [List.mem_singleton] at h2
        subst h2
        rcases he with he | he
        · exact .inl he
        · exact .inr (.inr he)
    · exact .inr (.inr h1)
  split at h
  · rename_i hpoly
    obtain ⟨⟨b, seen1⟩, hins, h⟩ := bind_eq_ok h
    obtain ⟨-, hbf, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have he1 : SetMem seen1 e := (hmem e).mpr (.inl rfl)
    have hsub1 : ∀ x, SetMem seen x → SetMem seen1 x := fun x hx => (hmem x).mpr (.inr hx)
    split at h
    · obtain ⟨n, hn, h⟩ := bind_eq_ok h
      have hcell := arena_index_cell hok.terms.nodesWF hn
      rw [cast_usize_val] at hcell
      have hwalk : ∀ (extra : List U32), NodeLevelsOK (InScope (arenaCell t.u.levels) ps.val hnd) n →
          (∀ c ∈ nodeChildren n, c ∈ extra) →
          PWalkOK t (InScope (arenaCell t.u.levels) ps.val hnd) seen1 (todo1.val ++ extra) := by
        intro extra hcl hch x hx
        rcases (hmem x).mp hx with rfl | hx
        · exact ⟨n, hcell, hcl, fun c hc => .inr (.inl (List.mem_append_right _ (hch c hc)))⟩
        · obtain ⟨n', hn', hc', hch'⟩ := hinv x hx
          refine ⟨n', hn', hc', fun c hc => ?_⟩
          rcases hch' c hc with h1 | h1 | h1
          · exact .inl (hsub1 c h1)
          · rw [hsplit] at h1
            rcases List.mem_append.mp h1 with h2 | h2
            · exact .inr (.inl (List.mem_append_left _ h2))
            · rw [List.mem_singleton] at h2
              subst h2
              exact .inl he1
          · exact .inr (.inr h1)
      have key : ∀ (todo2 : alloc.vec.Vec U32) (extra : List U32), loop todo2 t seen1 = ok r →
          todo2.val = todo1.val ++ extra → NodeLevelsOK (InScope (arenaCell t.u.levels) ps.val hnd) n →
          (∀ c ∈ nodeChildren n, c ∈ extra) →
          ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧ (∀ x, NonPoly t x → F x) ∧
            ScopeClosed t (InScope (arenaCell t.u.levels) ps.val hnd) F :=
        fun todo2 extra hl hv hcl hch =>
          finish todo2 seen1 hl hsub1 (by rw [hv]; exact hwalk extra hcl hch)
            (fun x hx => by rw [hv]; exact List.mem_append_left _ hx) (.inl he1)
      cases n with
      | App a b1 =>
        unwind h using [Layered.Nbe.vec_push]
        exact key _ [a, b1] h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
      | Lam a b1 =>
        unwind h using [Layered.Nbe.vec_push]
        exact key _ [a, b1] h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
      | Pi a b1 =>
        unwind h using [Layered.Nbe.vec_push]
        exact key _ [a, b1] h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
      | Let a b1 c =>
        unwind h using [Layered.Nbe.vec_push]
        exact key _ [a, b1, c] h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
      | Proj n1 i a =>
        unwind h using [Layered.Nbe.vec_push]
        exact key _ [a] h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
      | «Sort» l =>
        unwind h
        all_goals first
          | (cases Result.ok_injective h; cases hr)
          | exact key _ [] h (by simp) (allowed_inScope hnd hlw (by assumption) (by assumption))
              (by simp [nodeChildren])
      | Const c us =>
        unwind h
        all_goals first
          | (cases Result.ok_injective h; cases hr)
          | (subst_vars
             exact key _ [] h (by simp)
              (const_allowed hnd hlw (by assumption) (by assumption) (by assumption) (by assumption))
              (by simp [nodeChildren]))
      | _ =>
        unwind h
        exact key _ [] h (by simp) trivial (by simp [nodeChildren])
    · rename_i hb
      have he0 : SetMem seen e := hbf (by simpa using hb)
      refine finish todo1 seen1 h hsub1 (fun x hx => ?_) (fun _ hx => hx) (.inl he1)
      have hx' : SetMem seen x := by
        rcases (hmem x).mp hx with rfl | hx
        · exact he0
        · exact hx
      obtain ⟨n, hn, hc, hch⟩ := keep (.inl he0) x hx'
      exact ⟨n, hn, hc, fun c hc' => (hch c hc').imp (hsub1 c) id⟩
  · rename_i hpoly
    have hnp : NonPoly t e := ⟨m, hmc, by simpa using hpoly⟩
    exact finish todo1 seen h (fun _ hx => hx) (keep (.inr hnp)) (fun _ hx => hx) (.inr hnp)

/-- `inductive::params_within` (`inductive.rs:85-117`): every level of an accepted term reads over the
parameters. -/
theorem params_within_levelsOK {t : term.Terms} {e : U32} {ps : Slice U32} {raw : RawTerm}
    (hnd : ps.val.Nodup) (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (h : inductive.params_within t e ps = ok true) (hr : RawTermDenotes (arenaCell t.scope.nodes) e raw) :
    raw.LevelsOK (fun l => ∃ u, UnivDenotes (arenaCell t.u.levels) ps.val hnd l u) := by
  unfold inductive.params_within at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨seen, hseen, h⟩ := bind_eq_ok h
  have hnone : ∀ k, ¬ SetMem seen k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
    unwind hseen
    all_goals (cases Result.ok_injective hseen; simp [SetMem, KernelModel.FiniteMap.empty])
  obtain ⟨F, -, hF2, -, hF4⟩ :=
    params_within_loop_ok ps hnd _ _ _ _ h rfl hok hlw (fun x hx => absurd hx (hnone x))
  refine scopeClosed_levelsOK hok (fun l hl => ?_) hF4 hr (hF2 e ?_)
  · obtain ⟨r, hr⟩ := levelClosedA_denotes (ps := ps.val) (hnd := hnd) hl
    exact ⟨_, r, hr, rfl⟩
  · simp only [lift] at hy
    cases Result.ok_injective hy
    simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Slice.from_val, alloc.vec.Vec.val]

#print axioms params_within_levelsOK

end Layered.Check
