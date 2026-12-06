import Layered.Check.MinorPremise
import Layered.Check.QuotientDeclare

/-!
# Native Authorization on an Extended Term Store

`native::authorized` compares declarations reached from a name with the embedded reference
packages, reading the term store's node and level arenas. A positive answer reads only occupied
cells, so it stays positive on any store whose arenas extend them. `Match::level` replays on an
extended store with the same answer.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

theorem arena_cell_try_get {α : Type} {a : verified_arena.Arena α} {i : Usize} {x : α} :
    arenaCell a i.val = some x ↔ verified_arena.Arena.try_get a i = ok (some x) := by
  have hEq : ∀ hle, Usize.ofNatCore i.val hle = i := fun _ => UScalar.eq_of_val_eq rfl
  constructor
  · intro hc
    unfold arenaCell at hc
    split at hc
    · dsimp only at hc
      split at hc
      · rename_i hle hex
        have hspec := Classical.choose_spec hex
        rw [hc] at hspec
        simpa [hEq] using hspec
      · cases hc
    · cases hc
  · intro h
    unfold arenaCell
    split
    · dsimp only
      split
      · rename_i hex
        exact (Result.ok_injective (h.symm.trans ((congrArg (verified_arena.Arena.try_get a) (hEq _)).symm.trans
          (Classical.choose_spec hex)))).symm
      · rename_i hn
        exact absurd ⟨_, by rw [hEq]; exact h⟩ hn
    · rename_i hgt
      exact absurd (by scalar_tac) hgt

/-- An arena read answers exactly the arena's cell, whatever the arena's shape. -/
theorem index_cell_iff {α : Type} {a : verified_arena.Arena α} {i : Usize} {x : α} :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x ↔ arenaCell a i.val = some x := by
  rw [arena_cell_try_get]
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    verified_arena.Arena.try_get
  simp only [alloc.sync.Arc.deref, lift, bind_ok]
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    unfold core.option.Option.expect at h
    cases o with
    | none => simp at h
    | some y => cases Result.ok_injective h; exact ho
  · intro h
    rw [h, bind_ok]
    rfl

theorem index_ext {α : Type} {a b : verified_arena.Arena α} {i : Usize} {x : α} (hx : ArenaExtends a b)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index b i = ok x :=
  index_cell_iff.mpr (hx _ _ (index_cell_iff.mp h))

/-- Every index read of `a` answers the same in `b`. -/
def IndexExtends {α : Type} (a b : verified_arena.Arena α) : Prop :=
  ∀ i x, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x →
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index b i = ok x

theorem IndexExtends.refl {α : Type} (a : verified_arena.Arena α) : IndexExtends a a := fun _ _ h => h

theorem IndexExtends.of_extends {α : Type} {a b : verified_arena.Arena α} (hx : ArenaExtends a b) :
    IndexExtends a b := fun _ _ h => index_ext hx h

/-- `native::Match::level`, named apart so that a replay on the extended store can be stated within
the induction over the original run. -/
noncomputable def levelReplay := native.Match.level

theorem level_frame (t' : term.Terms) :
    ∀ (self : native.Match) (a b : U32) (r : Bool × native.Match),
      native.Match.level self a b = ok r →
      ArenaExtends self.actual.u.levels t'.u.levels →
      r.2.actual = self.actual ∧
        levelReplay { self with actual := t' } a b = ok (r.1, { r.2 with actual := t' }) := by
  partial_induct native.Match.level
  intro level ih self a b r h hxL
  unfold levelReplay
  rw [native.Match.level.eq_def]
  dsimp only at h ⊢
  obtain ⟨⟨bb, hs⟩, hins, h⟩ := bind_eq_ok h
  simp only [hins, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases bb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    rw [index_ext hxL hu, bind_ok]
    obtain ⟨u1, hu1, h⟩ := bind_eq_ok h
    rw [hu1, bind_ok]
    have hrec : ∀ (m : native.Match) (x y : U32) (q : Bool × native.Match),
        level m x y = ok q → m.actual = self.actual → q.2.actual = self.actual ∧
          native.Match.level { m with actual := t' } x y = ok (q.1, { q.2 with actual := t' }) := by
      intro m x y q hq hm
      have hxm : ArenaExtends m.actual.u.levels t'.u.levels := hm ▸ hxL
      obtain ⟨hact, hrep⟩ := ih m x y q hq hxm
      exact ⟨hact.trans hm, hrep⟩
    obtain ⟨s, hs', h⟩ := bind_eq_ok h
    cases u <;> cases u1 <;> simp only [bind_ok] at hs' ⊢
    all_goals try (cases Result.ok_injective hs'
                   simp only at h ⊢
                   cases Result.ok_injective h
                   exact ⟨rfl, rfl⟩)
    · -- Param / Param
      obtain ⟨i2, hi2, hs'⟩ := bind_eq_ok hs'
      obtain ⟨⟨o, x⟩, ho, hs'⟩ := bind_eq_ok hs'
      obtain ⟨i3, hi3, hs'⟩ := bind_eq_ok hs'
      obtain ⟨⟨o1, x1⟩, ho1, hs'⟩ := bind_eq_ok hs'
      simp only [hi2, ho, hi3, ho1, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs' ⊢
      cases o <;> cases o1 <;> simp only [bind_ok] at hs' ⊢
      · unfold native.Match.name at hs' ⊢
        obtain ⟨b2, hb2, hs'⟩ := bind_eq_ok hs'
        simp only [hb2, bind_ok] at hs' ⊢
        cases Result.ok_injective hs'
        simp only at h ⊢
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩
      all_goals
        cases Result.ok_injective hs'
        simp only at h ⊢
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩
    · -- Succ / Succ
      obtain ⟨⟨b2, self1⟩, hl, hs'⟩ := bind_eq_ok hs'
      obtain ⟨hact, hrep⟩ := hrec _ _ _ _ hl rfl
      dsimp only at hrep
      simp only [hrep, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs' ⊢
      cases Result.ok_injective hs'
      simp only at h ⊢
      cases Result.ok_injective h
      exact ⟨hact, rfl⟩
    all_goals
      -- Max / Max and IMax / IMax
      cases Result.ok_injective hs'
      simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
      obtain ⟨⟨b2, self1⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨hact, hrep⟩ := hrec _ _ _ _ hl rfl
      dsimp only at hrep
      simp only [hrep, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases Result.ok_injective h
        exact ⟨hact, rfl⟩
      | true =>
        simp only [↓reduceIte] at h ⊢
        obtain ⟨hact2, hrep2⟩ := hrec _ _ _ _ h hact
        exact ⟨hact2, hrep2⟩

#print axioms level_frame

/-- `Environment::same_name` and `native::same_name_modulo_copy`, named apart for their replays. -/
noncomputable def sameNameReplay := env.Environment.same_name
noncomputable def smcReplay := native.same_name_modulo_copy

/-- `Environment::same_name` answers the same when the first environment's name keys grow. -/
theorem same_name_frame {ev ev' other : env.Environment} (hK : IndexExtends ev.name_keys ev'.name_keys) :
    ∀ (n m : U32) (r : Bool), env.Environment.same_name ev n other m = ok r →
      sameNameReplay ev' n other m = ok r := by
  partial_induct env.Environment.same_name
  intro loop ih n m r h
  unfold sameNameReplay
  rw [env.Environment.same_name.eq_def]
  dsimp only at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨nk, hnk, h⟩ := bind_eq_ok h
  rw [hK _ _ hnk, bind_ok]
  obtain ⟨nk1, hnk1, h⟩ := bind_eq_ok h
  rw [hnk1, bind_ok]
  cases nk <;> cases nk1 <;> simp only at h ⊢ <;> try exact h
  all_goals
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    rw [hb1, bind_ok]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · simp only [↓reduceIte] at h ⊢
      exact ih _ _ _ h

set_option hygiene false in
/-- The tail of `same_name_modulo_copy` that compares the two names' keys. -/
local macro "smc_tail" : tactic => `(tactic| (
  simp only [bind_ok] at h ⊢
  obtain ⟨nk2, hnk2, h⟩ := bind_eq_ok h
  rw [hnk2, bind_ok]
  cases nk2 <;> simp only at h ⊢ <;> try exact h
  all_goals
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    rw [hb1, bind_ok]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · simp only [↓reduceIte] at h ⊢
      exact hrec _ _ _ h))

/-- `native::same_name_modulo_copy` answers the same when the first environment's name keys grow. -/
theorem same_name_modulo_copy_frame {ev ev' other : env.Environment} (hK : IndexExtends ev.name_keys ev'.name_keys) :
    ∀ (n m : U32) (r : Bool), native.same_name_modulo_copy ev n other m = ok r →
      smcReplay ev' n other m = ok r := by
  partial_induct native.same_name_modulo_copy
  intro loop ih n m r h
  have hrec : ∀ q m' b, loop q m' = ok b → native.same_name_modulo_copy ev' q other m' = ok b :=
    fun q m' b hb => ih _ _ _ hb
  unfold smcReplay
  rw [native.same_name_modulo_copy.eq_def]
  dsimp only at h ⊢
  simp only [env.Environment.impl.name_keys, lift, bind_ok] at h ⊢
  obtain ⟨nk, hnk, h0⟩ := bind_eq_ok h
  have hnk' := hK _ _ hnk
  simp only [hnk, hnk', bind_ok] at h ⊢
  clear h0
  cases nk with
  | Num p a =>
    simp only at h ⊢
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨nk1, hnk1, hs⟩ := bind_eq_ok hs
    have hnk1' := hK _ _ hnk1
    simp only [hnk1', bind_ok]
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases nk1 with
    | Str q s2 =>
      simp only at hs1 ⊢
      obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
      simp only [hb, bind_ok]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
        cases Result.ok_injective hs1
        simp only at hs ⊢
        cases Result.ok_injective hs
        smc_tail
      · simp only [↓reduceIte] at hs1 ⊢
        obtain ⟨b1, hb1, hs1⟩ := bind_eq_ok hs1
        simp only [hrec _ _ _ hb1, bind_ok]
        cases Result.ok_injective hs1
        simp only at hs ⊢
        cases Result.ok_injective hs
        simp only at h ⊢
        exact h
    | _ =>
      simp only at hs1 ⊢
      cases Result.ok_injective hs1
      simp only at hs ⊢
      cases Result.ok_injective hs
      smc_tail
  | _ => smc_tail

#print axioms same_name_modulo_copy_frame

/-- `StdModel.all`, named apart for its replay. -/
noncomputable def allReplay {I P T : Type} (it : core.iter.traits.iterator.Iterator I T)
    (pred : core.ops.function.FnMut P T Bool) := StdModel.all it pred

/-- `all` over a stateless predicate answers `true` again for a predicate state that answers `true`
wherever the first one does. -/
theorem all_true_frame {I P T : Type} {it : core.iter.traits.iterator.Iterator I T}
    {pred : core.ops.function.FnMut P T Bool} {c c' : P}
    (hstate : ∀ x b c1, pred.call_mut c x = ok (b, c1) → c1 = c)
    (hc : ∀ x, pred.call_mut c x = ok (true, c) → pred.call_mut c' x = ok (true, c')) :
    ∀ (self : I) (p : P) (r : I), StdModel.all it pred self p = ok (true, r) → p = c →
      allReplay it pred self c' = ok (true, r) := by
  partial_induct StdModel.all
  intro loop ih self p r h hp
  subst hp
  unfold allReplay
  rw [StdModel.all.eq_def]
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  simp only [hn, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases item with
  | none => exact h
  | some x =>
    dsimp only at h ⊢
    obtain ⟨⟨keep, p1⟩, hk, h⟩ := bind_eq_ok h
    have hp1 := hstate x keep p1 hk
    subst hp1
    cases keep with
    | false => simp [Aeneas.Std.uncurry_apply_pair] at h
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      rw [hc x hk, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte]
      exact ih self1 _ r h rfl

/-- `Match` retargeted to the term store `t`, the environment `ev`, and optionally the context `c`. -/
def retarget (m : native.Match) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context := m.context) : native.Match :=
  { m with actual := t, env := ev, context := c }

/-- `Match::name` answers `true` again over an environment whose name keys extend. -/
theorem match_name_frame {m : native.Match} {t' : term.Terms} {ev' : env.Environment}
    {c' : synthetic.Context}
    (hK : IndexExtends m.env.name_keys ev'.name_keys) {a b : U32} {r : Bool}
    (h : native.Match.name m a b = ok r) : native.Match.name (retarget m t' ev' c') a b = ok r := by
  unfold native.Match.name at h ⊢
  have := same_name_modulo_copy_frame hK a b r h
  unfold smcReplay at this
  exact this

/-- `Match::names` answers `true` again over an environment whose name keys extend. -/
theorem match_names_frame {m : native.Match} {t' : term.Terms} {ev' : env.Environment}
    {c' : synthetic.Context}
    (hK : IndexExtends m.env.name_keys ev'.name_keys) {a b : Slice U32} {m1 : native.Match}
    (h : native.Match.names m a b = ok (true, m1)) :
    m1 = m ∧ native.Match.names (retarget m t' ev' c') a b = ok (true, retarget m t' ev' c') := by
  unfold native.Match.names at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hlen
    simp only [hlen, ↓reduceIte]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨z, hz, h⟩ := bind_eq_ok h
    obtain ⟨⟨b1, z1⟩, hall, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨rfl, ?_⟩
    rw [hi2, bind_ok, hz, bind_ok]
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.all at hall ⊢
    have hall' := all_true_frame (c := m) (c' := retarget m t' ev' c')
      (fun x b c1 hx1 => by
        simp only [native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool.call_mut] at hx1
        obtain ⟨b2, -, hx1⟩ := bind_eq_ok hx1
        exact (Prod.mk.inj (Result.ok_injective hx1)).2.symm)
      (fun x hx1 => by
        obtain ⟨xa, xb⟩ := x
        simp only [Aeneas.Std.uncurry_apply_pair, native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool.call_mut] at hx1 ⊢
        obtain ⟨b2, hb2, hx1⟩ := bind_eq_ok hx1
        cases (Prod.mk.inj (Result.ok_injective hx1)).1
        rw [match_name_frame (c' := c') hK hb2, bind_ok])
      z m z1 hall rfl
    unfold allReplay at hall'
    rw [hall']
    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
  · cases (Prod.mk.inj (Result.ok_injective h)).1

#print axioms match_names_frame

/-- The level handles a universe node points to. -/
def univChildren : level_ast.Univ → List U32
  | .Succ a => [a]
  | .Max a b => [a, b]
  | .IMax a b => [a, b]
  | _ => []

/-- The level arenas of `ts` and `tt` agree on the level handles `Q`, which are closed under children
in `ts`. -/
def LevelsAgree (Q : U32 → Prop) (ts tt : term.Terms) : Prop :=
  ∀ l u, Q l → arenaCell ts.u.levels l.val = some u →
    arenaCell tt.u.levels l.val = some u ∧ ∀ c ∈ univChildren u, Q c

/-- `Match::level` answers the same on a term store whose level arena agrees on the compared handles,
over an environment whose name keys extend. -/
theorem level_agree_frame {ts tt : term.Terms} {evs evt : env.Environment}
    {ctx ctxt : synthetic.Context} {Q : U32 → Prop}
    (hQ : LevelsAgree Q ts tt)
    (hK : IndexExtends evs.name_keys evt.name_keys) :
    ∀ (self : native.Match) (a b : U32) (r : Bool × native.Match),
      native.Match.level self a b = ok r → self.actual = ts → self.env = evs → self.context = ctx → Q a →
      r.2.actual = ts ∧ r.2.env = evs ∧ r.2.context = ctx ∧
        levelReplay (retarget self tt evt ctxt) a b = ok (r.1, retarget r.2 tt evt ctxt) := by
  partial_induct native.Match.level
  intro level ih self a b r h hact henv hctx hQa
  unfold levelReplay
  rw [native.Match.level.eq_def]
  dsimp only at h ⊢
  obtain ⟨⟨bb, hs⟩, hins, h⟩ := bind_eq_ok h
  simp only [retarget, hins, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases bb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases Result.ok_injective h
    exact ⟨hact, henv, hctx, rfl⟩
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    have hcell := index_cell_iff.mp hu
    rw [hact] at hcell
    obtain ⟨hcell', hch⟩ := hQ a u hQa (by rw [U32.cast_Usize_val_eq] at hcell; exact hcell)
    rw [index_cell_iff.mpr (by rw [U32.cast_Usize_val_eq]; exact hcell'), bind_ok]
    obtain ⟨u1, hu1, h⟩ := bind_eq_ok h
    rw [hu1, bind_ok]
    have hrec : ∀ (m : native.Match) (x y : U32) (q : Bool × native.Match),
        level m x y = ok q → m.actual = ts → m.env = evs → m.context = ctx → Q x → q.2.actual = ts ∧ q.2.env = evs ∧ q.2.context = ctx ∧
          native.Match.level { m with actual := tt, env := evt, context := ctxt } x y =
            ok (q.1, { q.2 with actual := tt, env := evt, context := ctxt }) :=
      fun m x y q hq hm he hc hx => ih m x y q hq hm he hc hx
    obtain ⟨s, hs', h⟩ := bind_eq_ok h
    cases u <;> cases u1 <;> simp only [bind_ok] at hs' ⊢
    all_goals try (cases Result.ok_injective hs'
                   simp only at h ⊢
                   cases Result.ok_injective h
                   exact ⟨hact, henv, hctx, rfl⟩)
    · -- Param / Param
      obtain ⟨i2, hi2, hs'⟩ := bind_eq_ok hs'
      obtain ⟨⟨o, x⟩, ho, hs'⟩ := bind_eq_ok hs'
      obtain ⟨i3, hi3, hs'⟩ := bind_eq_ok hs'
      obtain ⟨⟨o1, x1⟩, ho1, hs'⟩ := bind_eq_ok hs'
      simp only [hi2, ho, hi3, ho1, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs' ⊢
      cases o <;> cases o1 <;> simp only [bind_ok] at hs' ⊢
      · obtain ⟨b2, hb2, hs'⟩ := bind_eq_ok hs'
        have hb2' := match_name_frame (m := { self with levels := hs }) (t' := tt) (ev' := evt) (c' := ctxt)
          (by rw [henv]; exact hK) hb2
        simp only [retarget] at hb2'
        rw [hb2', bind_ok]
        cases Result.ok_injective hs'
        simp only [bind_ok] at h ⊢
        cases Result.ok_injective h
        exact ⟨hact, henv, hctx, rfl⟩
      all_goals
        cases Result.ok_injective hs'
        simp only at h ⊢
        cases Result.ok_injective h
        exact ⟨hact, henv, hctx, rfl⟩
    · -- Succ / Succ
      obtain ⟨⟨b2, self1⟩, hl, hs'⟩ := bind_eq_ok hs'
      obtain ⟨hact1, henv1, hctx1, hrep⟩ := hrec _ _ _ _ hl hact henv hctx (hch _ (by simp [univChildren]))
      simp only [hrep, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs' ⊢
      cases Result.ok_injective hs'
      simp only at h ⊢
      cases Result.ok_injective h
      exact ⟨hact1, henv1, hctx1, rfl⟩
    all_goals
      -- Max / Max and IMax / IMax
      cases Result.ok_injective hs'
      simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
      obtain ⟨⟨b2, self1⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨hact1, henv1, hctx1, hrep⟩ := hrec _ _ _ _ hl hact henv hctx (hch _ (by simp [univChildren]))
      simp only [hrep, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases Result.ok_injective h
        exact ⟨hact1, henv1, hctx1, rfl⟩
      | true =>
        simp only [↓reduceIte] at h ⊢
        exact hrec _ _ _ _ h hact1 henv1 hctx1 (hch _ (by simp [univChildren]))

#print axioms level_agree_frame

/-- `Match::expr`'s loop over universe arguments, named apart for its replay. -/
noncomputable def exprLoopReplay := native.Match.expr_loop

/-- The universe-argument loop of `Match::expr` matches again on a store agreeing on the compared levels:
its state carries no handle of the store. -/
theorem expr_loop_frame {ts tt : term.Terms} {evs evt : env.Environment}
    {ctx ctxt : synthetic.Context} {Q : U32 → Prop}
    (hQ : LevelsAgree Q ts tt)
    (hK : IndexExtends evs.name_keys evt.name_keys) {actual : Std.U32} {expected : Std.U32} {a : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {b : Std.U32} {vs : expr_ast.universe_args.UniverseArgs} {s : scope_backend.Storage} {s1 : scope_backend.Storage} {s2 : Slice Std.U32} {s3 : Slice Std.U32} {t : term.Terms} {e : env.Environment} {c : synthetic.Context} {t1 : term.Terms} {e1 : env.Environment} {im : parse.IndexMap} {im1 : parse.IndexMap} {im2 : parse.IndexMap} {i : Std.Usize} {nz : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner} {v : alloc.vec.Vec parse.Job} {b1 : Bool} {b2 : Bool} {dg : parse.DepGraph} {v1 : alloc.vec.Vec parse.Dispatched} {o : Option parse.PendingBatch} {b3 : Bool} {v2 : alloc.vec.Vec nbe.Store} {s4 : nbe.Store} {a1 : alloc.sync.Arc synthetic.Context} {t2 : (Std.U64 × (Option Std.U32) × Std.U64)} {b4 : Bool} {i1 : Std.U64} {v3 : alloc.vec.Vec Bool} {v4 : alloc.vec.Vec Std.U32} {hm : std.collections.hash.map.HashMap Std.U32 Std.U8 rustc_hash.FxBuildHasher alloc.alloc.Global} {v5 : alloc.vec.Vec Std.U64} {v6 : alloc.vec.Vec Std.U64} {hm1 : std.collections.hash.map.HashMap Std.U64 Std.U8 rustc_hash.FxBuildHasher alloc.alloc.Global} {v7 : alloc.vec.Vec Std.U8} {v8 : alloc.vec.Vec Std.U32} {v9 : alloc.vec.Vec (Std.U32 × Std.U8)} {o1 : Option Std.U64} {v10 : alloc.vec.Vec Std.Usize} {b5 : Bool} {b6 : Bool} {o2 : Option parse.Clique} {mv : parse.views.ModuleViews} {f : declaration.identical.Fingerprints} {b7 : Bool} {o3 : Option Std.U32} {hm2 : std.collections.hash.map.HashMap Std.U32 env.Decl rustc_hash.FxBuildHasher alloc.alloc.Global} {hm3 : std.collections.hash.map.HashMap Std.U32 (alloc.vec.Vec Std.U32) rustc_hash.FxBuildHasher alloc.alloc.Global} {s' : scope_backend.Storage} {t' : term.Terms} {e' : env.Environment} {c' : synthetic.Context} :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter U32))
      (self m1 : native.Match),
      native.Match.expr_loop iter self actual expected a us b vs s s1 s2 s3 t e c t1 e1 im im1 im2 i nz v b1 b2 dg v1 o b3 v2 s4 a1 t2 b4 i1 v3 v4 hm v5 v6 hm1 v7 v8 v9 o1 v10 b5 b6 o2 mv f b7 o3 hm2 hm3 = ok (Sum.inl m1) →
      self.actual = ts → self.env = evs → self.context = ctx → (∀ x ∈ sliceRest iter.fst, Q x) →
      m1.actual = ts ∧ m1.env = evs ∧ m1.context = ctx ∧
        exprLoopReplay iter (retarget self tt evt ctxt) actual expected a us b vs s' s1 s2 s3 t' e' c' t1 e1 im im1 im2 i nz v b1 b2 dg v1 o b3 v2 s4 a1 t2 b4 i1 v3 v4 hm v5 v6 hm1 v7 v8 v9 o1 v10 b5 b6 o2 mv f b7 o3 hm2 hm3 = ok (Sum.inl (retarget m1 tt evt ctxt)) := by
  partial_induct native.Match.expr_loop
  intro loop ih iter self m1 h hact henv hctx hQi
  unfold exprLoopReplay
  rw [native.Match.expr_loop.eq_def]
  dsimp only at h ⊢
  obtain ⟨⟨o4, iter1⟩, hn, h⟩ := bind_eq_ok h
  rw [hn, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  rcases zip_slice_next hn with ⟨rfl, -⟩ | ⟨u, v11, rfl, hfst, -⟩
  · cases Result.ok_injective h
    exact ⟨hact, henv, hctx, rfl⟩
  · dsimp only at h ⊢
    obtain ⟨⟨b8, self1⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨hact1, henv1, hctx1, hrep⟩ := level_agree_frame (ctxt := ctxt) hQ hK self u v11 (b8, self1) hl hact henv hctx
      (hQi u (by rw [hfst]; exact List.mem_cons_self))
    unfold levelReplay at hrep
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases b8 with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨h1, h2, hc3, h3⟩ := ih iter1 self1 m1 h hact1 henv1 hctx1
        (fun x hx => hQi x (by rw [hfst]; exact List.mem_cons_of_mem _ hx))
      refine ⟨h1, h2, hc3, ?_⟩
      simp only [hrep, bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte]
      exact h3

#print axioms expr_loop_frame

/-- The node arenas of `ts` and `tt` agree on the expression handles `P`, which are closed under children
in `ts` and whose nodes mention only level handles `Q`. -/
def NodesAgree (P Q : U32 → Prop) (ts tt : term.Terms) : Prop :=
  ∀ e x, P e → arenaCell ts.scope.nodes e.val = some x →
    arenaCell tt.scope.nodes e.val = some x ∧ (∀ c ∈ nodeChildren x, P c) ∧ NodeLevelsOK Q x

/-- `Match::expr`, named apart for its replay. -/
noncomputable def exprReplay := native.Match.expr

/-- `Match::expr` accepts again on a term store agreeing on the compared handles, over an environment whose
name keys extend and which resolves every spelling the first one resolves to the same name. -/
theorem expr_true_frame {ts tt : term.Terms} {evs evt : env.Environment}
    {ctx ctxt : synthetic.Context} {P Q : U32 → Prop}
    (hP : NodesAgree P Q ts tt) (hQ : LevelsAgree Q ts tt)
    (hK : IndexExtends evs.name_keys evt.name_keys)
    (hres : ∀ text n, synthetic.resolve evs ctx text = ok (some n) → synthetic.resolve evt ctxt text = ok (some n)) :
    ∀ (self : native.Match) (a b : U32) (r : Bool × native.Match),
      native.Match.expr self a b = ok r → r.1 = true → self.actual = ts → self.env = evs → self.context = ctx → P a →
      r.2.actual = ts ∧ r.2.env = evs ∧ r.2.context = ctx ∧
        exprReplay (retarget self tt evt ctxt) a b = ok (true, retarget r.2 tt evt ctxt) := by
  partial_induct native.Match.expr
  intro expr ih self a b r h htrue hact henv hctx hPa
  have hrec : ∀ (m : native.Match) (x y : U32) (q : Bool × native.Match),
      expr m x y = ok q → q.1 = true → m.actual = ts → m.env = evs → m.context = ctx → P x → q.2.actual = ts ∧ q.2.env = evs ∧ q.2.context = ctx ∧
        native.Match.expr { m with actual := tt, env := evt, context := ctxt } x y =
          ok (true, { q.2 with actual := tt, env := evt, context := ctxt }) :=
    fun m x y q hq ht hm he hc hx => ih m x y q hq ht hm he hc hx
  unfold exprReplay
  rw [native.Match.expr.eq_def]
  dsimp only at h ⊢
  obtain ⟨⟨bb, hs⟩, hins, h⟩ := bind_eq_ok h
  simp only [retarget, hins, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases bb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases Result.ok_injective h
    exact ⟨hact, henv, hctx, rfl⟩
  | true =>
    simp only [↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h ⊢
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    have hcell := index_cell_iff.mp hn
    rw [hact, U32.cast_Usize_val_eq] at hcell
    obtain ⟨hcell', hch, hlv⟩ := hP a n hPa hcell
    rw [index_cell_iff.mpr (by rw [U32.cast_Usize_val_eq]; exact hcell'), bind_ok]
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    rw [hn1, bind_ok]
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have hfalse : ∀ (m' : native.Match), s2 = Sum.inr (false, m') → False := by
      intro m' he
      subst he
      simp only at h
      cases Result.ok_injective h
      simp at htrue
    have hans : ∀ (bv : Bool) (m' : native.Match), s2 = Sum.inr (bv, m') → r = (bv, m') := by
      intro bv m' he
      subst he
      simp only at h
      exact (Result.ok_injective h).symm
    cases n with
    | Bound x =>
      cases n1 <;> simp only at hs2 ⊢
      all_goals try (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
      cases Result.ok_injective hs2
      obtain rfl := hans _ _ rfl
      simp only at htrue
      refine ⟨hact, henv, hctx, ?_⟩
      simp only [htrue, bind_ok]
    | Free x =>
      cases n1 <;> simp only at hs2 ⊢ <;> (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
    | Str x =>
      cases n1 <;> simp only at hs2 ⊢
      all_goals try (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
      obtain ⟨b2, hb2, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      obtain rfl := hans _ _ rfl
      simp only at htrue
      subst htrue
      refine ⟨hact, henv, hctx, ?_⟩
      simp only [hb2, bind_ok]
    | «Sort» x =>
      cases n1 <;> simp only at hs2 ⊢
      all_goals try (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
      obtain ⟨⟨b2, self1⟩, hl, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      obtain rfl := hans _ _ rfl
      simp only at htrue
      subst htrue
      obtain ⟨hact1, henv1, hctx1, hrep⟩ := level_agree_frame (ctxt := ctxt) hQ hK _ _ _ _ hl hact henv hctx hlv
      unfold levelReplay at hrep
      simp only [retarget] at hrep
      refine ⟨hact1, henv1, hctx1, ?_⟩
      simp only [hrep, bind_ok, Aeneas.Std.uncurry_apply_pair]
    | App x y | Lam x y | Pi x y =>
      cases n1 <;> simp only at hs2 ⊢
      all_goals try (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
      cases Result.ok_injective hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
      obtain ⟨⟨b2, self1⟩, hl, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases Result.ok_injective h
        simp at htrue
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨hact1, henv1, hctx1, hrep1⟩ := hrec _ _ _ _ hl rfl hact henv hctx (hch x (by simp [nodeChildren]))
        obtain ⟨hact2, henv2, hctx2, hrep2⟩ := hrec _ _ _ _ h htrue hact1 henv1 hctx1 (hch y (by simp [nodeChildren]))
        refine ⟨hact2, henv2, hctx2, ?_⟩
        simp only [hrep1, hrep2, bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte]
    | Let x y z =>
      cases n1 <;> simp only at hs2 ⊢
      all_goals try (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
      obtain ⟨⟨b2, self1⟩, hl1, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        exact (hfalse _ rfl).elim
      | true =>
        simp only [↓reduceIte] at hs2
        obtain ⟨⟨b3, self2⟩, hl2, hs2⟩ := bind_eq_ok hs2
        simp only [Aeneas.Std.uncurry_apply_pair] at hs2
        cases b3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          cases Result.ok_injective hs2
          exact (hfalse _ rfl).elim
        | true =>
          simp only [↓reduceIte] at hs2
          obtain ⟨⟨b4, self3⟩, hl3, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          obtain rfl := hans _ _ rfl
          simp only at htrue
          subst htrue
          obtain ⟨a1, e1, c1, r1⟩ := hrec _ _ _ _ hl1 rfl hact henv hctx (hch x (by simp [nodeChildren]))
          obtain ⟨a2, e2, c2, r2⟩ := hrec _ _ _ _ hl2 rfl a1 e1 c1 (hch y (by simp [nodeChildren]))
          obtain ⟨a3, e3, c3, r3⟩ := hrec _ _ _ _ hl3 rfl a2 e2 c2 (hch z (by simp [nodeChildren]))
          refine ⟨a3, e3, c3, ?_⟩
          simp only [r1, r2, r3, bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte]
    | Proj p i2 x =>
      cases n1 <;> simp only at hs2 ⊢
      all_goals try (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
      obtain ⟨v, hv, hs2⟩ := bind_eq_ok hs2
      simp only [hv, bind_ok]
      obtain ⟨b2, hb2, hs2⟩ := bind_eq_ok hs2
      have hb2' := match_name_frame (m := { self with dependencies := v, expressions := hs }) (t' := tt)
        (ev' := evt) (c' := ctxt) (by rw [henv]; exact hK) hb2
      simp only [retarget] at hb2'
      simp only [hb2', bind_ok]
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        exact (hfalse _ rfl).elim
      | true =>
        simp only [↓reduceIte] at hs2 ⊢
        split at hs2
        · rename_i hb3
          obtain ⟨⟨b4, self1⟩, hl, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          obtain rfl := hans _ _ rfl
          simp only at htrue
          subst htrue
          obtain ⟨a1, e1, c1, r1⟩ := hrec _ _ _ _ hl rfl hact henv hctx (hch x (by simp [nodeChildren]))
          refine ⟨a1, e1, c1, ?_⟩
          simp only [hb3, r1, bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte]
        · cases Result.ok_injective hs2
          exact (hfalse _ rfl).elim
    | Nat x =>
      cases n1 <;> simp only at hs2 ⊢
      all_goals try (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
      obtain ⟨mm, hmm, hs2⟩ := bind_eq_ok hs2
      simp only [hmm, bind_ok]
      obtain ⟨o, ho, hs2⟩ := bind_eq_ok hs2
      simp only [ho, bind_ok]
      cases o with
      | none =>
        simp only at hs2 ⊢
        obtain ⟨b2, hb2, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        obtain rfl := hans _ _ rfl
        simp only at htrue
        subst htrue
        refine ⟨hact, henv, hctx, ?_⟩
        simp only [hb2, bind_ok]
      | some n2 =>
        simp only at hs2 ⊢
        obtain ⟨o1, ho1, hs2⟩ := bind_eq_ok hs2
        cases o1 with
        | none =>
          simp only at hs2
          cases Result.ok_injective hs2
          exact (hfalse _ rfl).elim
        | some actual1 =>
          rw [henv, hctx] at ho1
          simp only [hres _ _ ho1, bind_ok]
          simp only at hs2 ⊢
          obtain ⟨v, hv, hs2⟩ := bind_eq_ok hs2
          simp only [hv, bind_ok]
          obtain ⟨b2, hb2, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          obtain rfl := hans _ _ rfl
          simp only at htrue
          subst htrue
          refine ⟨hact, henv, hctx, ?_⟩
          simp only [hb2, bind_ok]
    | Const x us =>
      cases n1 <;> simp only at hs2 ⊢
      all_goals try (cases Result.ok_injective hs2; exact (hfalse _ rfl).elim)
      obtain ⟨v, hv, hs2⟩ := bind_eq_ok hs2
      simp only [hv, bind_ok]
      obtain ⟨b2, hb2, hs2⟩ := bind_eq_ok hs2
      have hb2' := match_name_frame (m := { self with dependencies := v, expressions := hs }) (t' := tt)
        (ev' := evt) (c' := ctxt) (by rw [henv]; exact hK) hb2
      simp only [retarget] at hb2'
      simp only [hb2', bind_ok]
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        exact (hfalse _ rfl).elim
      | true =>
        simp only [↓reduceIte] at hs2 ⊢
        obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
        simp only [hs3, bind_ok]
        obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
        simp only [hs4, bind_ok]
        split at hs2
        · cases Result.ok_injective hs2
          exact (hfalse _ rfl).elim
        · rename_i hlen
          simp only [hlen]
          obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
          simp only [hi4, bind_ok]
          obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
          simp only [hi5, bind_ok]
          obtain ⟨z, hz, hs2⟩ := bind_eq_ok hs2
          simp only [hz, bind_ok]
          obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
          cases s5 with
          | inr _ =>
            cases Result.ok_injective hs2
            exact (hfalse _ rfl).elim
          | inl m =>
            cases Result.ok_injective hs2
            obtain rfl := hans _ _ rfl
            have hQi : ∀ l ∈ sliceRest z.fst, Q l := by
              unfold core.slice.Slice.iter at hi4
              cases Result.ok_injective hi4
              simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
                core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hz
              cases Result.ok_injective hz
              unfold expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref at hs3
              simp only [sliceRest, List.drop_zero]
              rw [universe_args_slice hs3]
              exact hlv
            obtain ⟨a1, e1, c1, r1⟩ := expr_loop_frame (ctxt := ctxt) hQ hK (s' := tt.scope) (t' := tt) (e' := evt) (c' := ctxt)
              z _ m hs5 hact henv hctx hQi
            unfold exprLoopReplay at r1
            simp only [retarget] at r1
            refine ⟨a1, e1, c1, ?_⟩
            simp only [r1, bind_ok, Bool.false_eq_true, ↓reduceIte]

#print axioms expr_true_frame

/-- `Match::kind`'s loop over recursor rules, named apart for its replay. -/
noncomputable def kindLoopReplay := native.Match.kind_loop

/-- The rule loop of `Match::kind` accepts again on a store agreeing on the compared handles. -/
theorem kind_loop_frame {ts tt : term.Terms} {evs evt : env.Environment}
    {ctx ctxt : synthetic.Context} {P Q : U32 → Prop}
    (hP : NodesAgree P Q ts tt) (hQ : LevelsAgree Q ts tt)
    (hK : IndexExtends evs.name_keys evt.name_keys)
    (hres : ∀ text n, synthetic.resolve evs ctx text = ok (some n) → synthetic.resolve evt ctxt text = ok (some n))
    {a b : env.Kind} {ap ai am an : Usize} {ar : alloc.vec.Vec env.Rule} {ak : Bool} {i : U32}
    {bp bi bm bn : Usize} {br : alloc.vec.Vec env.Rule} {bk : Bool} {i1 : U32} {s : Slice env.Rule}
    {t : term.Terms} {e : env.Environment} {c : synthetic.Context} {r : native.Reference}
    {t' : term.Terms} {e' : env.Environment} {c' : synthetic.Context} :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter env.Rule) (core.slice.iter.Iter env.Rule))
      (self m1 : native.Match),
      native.Match.kind_loop iter self a b ap ai am an ar ak i bp bi bm bn br bk i1 s t e c r = ok (Sum.inl m1) →
      self.actual = ts → self.env = evs → self.context = ctx → (∀ x ∈ sliceRest iter.fst, P x.rhs) →
      m1.actual = ts ∧ m1.env = evs ∧ m1.context = ctx ∧
        kindLoopReplay iter (retarget self tt evt ctxt) a b ap ai am an ar ak i bp bi bm bn br bk i1 s t' e' c' r =
          ok (Sum.inl (retarget m1 tt evt ctxt)) := by
  partial_induct native.Match.kind_loop
  intro loop ih iter self m1 h hact henv hctx hPi
  unfold kindLoopReplay
  rw [native.Match.kind_loop.eq_def]
  dsimp only at h ⊢
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  rw [hn, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  rcases zip_slice_next hn with ⟨rfl, -⟩ | ⟨a1, b1, rfl, hfst, -⟩
  · cases Result.ok_injective h
    exact ⟨hact, henv, hctx, rfl⟩
  · dsimp only at h ⊢
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
    have hb2' := match_name_frame (m := self) (t' := tt) (ev' := evt) (c' := ctxt) (by rw [henv]; exact hK) hb2
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      simp at h
    | true =>
      simp only [↓reduceIte] at hs1
      split at hs1
      · cases Result.ok_injective hs1
        simp at h
      · rename_i hnf
        obtain ⟨⟨b3, self1⟩, he, hs1⟩ := bind_eq_ok hs1
        simp only [Aeneas.Std.uncurry_apply_pair] at hs1
        cases b3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          cases Result.ok_injective hs1
          simp at h
        | true =>
          simp only [↓reduceIte] at hs1
          cases Result.ok_injective hs1
          simp only at h
          obtain ⟨a2, e2, c2, r2⟩ := expr_true_frame hP hQ hK hres self a1.rhs b1.rhs
            (true, self1) he rfl hact henv hctx (hPi a1 (by rw [hfst]; exact List.mem_cons_self))
          unfold exprReplay at r2
          obtain ⟨a3, e3, c3, r3⟩ := ih iter1 self1 m1 h a2 e2 c2
            (fun x hx => hPi x (by rw [hfst]; exact List.mem_cons_of_mem _ hx))
          refine ⟨a3, e3, c3, ?_⟩
          simp only [hb2', hnf, r2, bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
          exact r3

#print axioms kind_loop_frame

/-- `Match::kind` accepts again on a term store agreeing on the compared handles of the kind. -/
theorem kind_true_frame {ts tt : term.Terms} {evs evt : env.Environment}
    {ctx ctxt : synthetic.Context} {P Q : U32 → Prop}
    (hP : NodesAgree P Q ts tt) (hQ : LevelsAgree Q ts tt)
    (hK : IndexExtends evs.name_keys evt.name_keys)
    (hres : ∀ text n, synthetic.resolve evs ctx text = ok (some n) → synthetic.resolve evt ctxt text = ok (some n))
    {m m1 : native.Match} {k k' : env.Kind}
    (h : native.Match.kind m k k' = ok (true, m1)) (hact : m.actual = ts) (henv : m.env = evs) (hctx : m.context = ctx)
    (hdef : ∀ v hints, k = .Definition v hints → P v)
    (hrec : ∀ np ni nm nmin rules kk ind, k = .Recursor np ni nm nmin rules kk ind → ∀ r ∈ rules.val, P r.rhs) :
    m1.actual = ts ∧ m1.env = evs ∧ m1.context = ctx ∧
      native.Match.kind (retarget m tt evt ctxt) k k' = ok (true, retarget m1 tt evt ctxt) := by
  have hK0 : IndexExtends m.env.name_keys evt.name_keys := by rw [henv]; exact hK
  unfold native.Match.kind at h ⊢
  cases k <;> cases k' <;> simp only at h ⊢
  all_goals try (cases (Prod.mk.inj (Result.ok_injective h)).1; done)
  all_goals try (cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨hact, henv, hctx, rfl⟩)
  · -- Definition
    obtain ⟨a2, e2, c2, r2⟩ := expr_true_frame hP hQ hK hres m _ _ (true, m1) h rfl hact henv hctx
      (hdef _ _ rfl)
    unfold exprReplay at r2
    exact ⟨a2, e2, c2, r2⟩
  · -- Inductive
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    simp only [hb1, bind_ok]
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | true =>
    simp only [↓reduceIte] at h ⊢
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
    simp only [hb2, bind_ok]
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | true =>
    simp only [↓reduceIte] at h ⊢
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
    simp only [hb3, bind_ok]
    cases b3 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | true =>
    simp only [↓reduceIte] at h ⊢
    obtain ⟨⟨b4, self1⟩, hn1, hn2⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at hn2
    cases b4 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hn2
      cases (Prod.mk.inj (Result.ok_injective hn2)).1
    | true =>
    simp only [↓reduceIte] at hn2
    clear h
    obtain ⟨rfl, hn1'⟩ := match_names_frame (t' := tt) (c' := ctxt) hK0 hn1
    obtain ⟨rfl, hn2'⟩ := match_names_frame (t' := tt) (c' := ctxt) hK0 hn2
    refine ⟨hact, henv, hctx, ?_⟩
    simp only [hn1', hn2', bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte]
  · -- Constructor
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
    have hb2' := match_name_frame (t' := tt) (c' := ctxt) hK0 hb2
    simp only [hb2', bind_ok]
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | true =>
    simp only [↓reduceIte] at h ⊢
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
    simp only [hb3, bind_ok]
    cases b3 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | true =>
    simp only [↓reduceIte] at h ⊢
    obtain ⟨b4, hb4, h⟩ := bind_eq_ok h
    simp only [hb4, bind_ok]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hact, henv, hctx, rfl⟩
  · -- Recursor
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    simp only [hb1, bind_ok]
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).1
    rename_i hlen
    simp only [hlen]
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    simp only [hi4, bind_ok]
    obtain ⟨iter, hz, h⟩ := bind_eq_ok h
    simp only [hz, bind_ok]
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | inl m2 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hPi : ∀ x ∈ sliceRest iter.fst, P x.rhs := by
      simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
        SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter, bind_ok] at hz
      cases Result.ok_injective hz
      dsimp only
      rw [slice_iter_rest hi4]
      exact hrec _ _ _ _ _ _ _ rfl
    obtain ⟨a2, e2, c2, r2⟩ := kind_loop_frame hP hQ hK hres (t' := tt) (e' := evt) (c' := ctxt)
      iter m _ hs1 hact henv hctx hPi
    unfold kindLoopReplay at r2
    refine ⟨a2, e2, c2, ?_⟩
    simp only [retarget] at r2 ⊢
    simp only [r2, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · -- Quot
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
    simp only [hb2, bind_ok]
    obtain ⟨hb, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    subst hb
    exact ⟨hact, henv, hctx, rfl⟩

#print axioms kind_true_frame

end Layered.Check
