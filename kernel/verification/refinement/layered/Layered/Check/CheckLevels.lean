import Layered.Check.HasOcc
import Layered.Check.QuoteMotive
import Layered.Nbe.Physical.InvBatchD

/-!
# Level Checks of Query Results

`parse::query::check_levels` (`parse/query.rs:90-132`) walks a query's result and checks every `Sort` level
and every constant's universe argument with `Universes::level_allowed` against the checker's parameters. An
accepted walk over a well-formed store certifies `TermLevelsIn` of the result in the checker's world.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Every in-range handle of a well-formed level arena matches itself as a source level of the world
reading that arena. -/
theorem lvlMatchesSrc_self {en : nbe.Engine} (hw : LevelArenaWF en.t.u.levels) :
    ∀ (n : Nat) (l : U32), l.val = n → l.val < arenaLen en.t.u.levels →
      LvlMatchesSrc (engineWorld en) en.t.u.levels l l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hlt
    obtain ⟨node, hnode⟩ : ∃ node, arenaCell en.t.u.levels l.val = some node := by
      rw [arenaCell_eq_append hw.mem]
      refine ⟨_, List.getElem?_eq_getElem ?_⟩
      unfold arenaLen at hlt
      simp only [List.length_append, ← hw.mem.baseLen]
      exact hlt
    have hsrc : (engineWorld en).srcLevel l = some node := hnode
    have hear := hw.earlier _ _ hnode
    cases node with
    | Zero => exact .zero hnode hsrc
    | Param p => exact .param hnode hsrc
    | Succ a =>
      have ha : a.val < l.val := hear
      exact .succ hnode hsrc (ih a.val (by omega) a rfl (by omega))
    | Max a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hear
      exact .max hnode hsrc (ih a.val (by omega) a rfl (by omega)) (ih b.val (by omega) b rfl (by omega))
    | IMax a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hear
      exact .imax hnode hsrc (ih a.val (by omega) a rfl (by omega)) (ih b.val (by omega) b rfl (by omega))

/-- `Universes::level_allowed` accepting an in-range level certifies that its source tree uses only the
given parameters. -/
theorem level_allowed_usesOnly {en : nbe.Engine} {l : U32} {ps : alloc.vec.Vec U32}
    (hw : LevelArenaWF en.t.u.levels) (hl : l.val < arenaLen en.t.u.levels)
    (h : term.Universes.level_allowed en.t.u l (alloc.vec.Vec.deref ps) = Result.ok true) :
    (engineWorld en).LevelUsesOnly l ps.val := by
  have hps : (alloc.vec.Vec.deref ps).val = ps.val := by simp only [alloc.vec.Vec.deref, Slice.from_val]
  exact hps ▸ (verified_level_scope_allowed_sound (W := engineWorld en) hw.mem h).2 l (lvlMatchesSrc_self hw _ l rfl hl)

/-- A set of nodes closed under children whose levels use only `ps` holds terms whose levels use only `ps`. -/
theorem closedClean_termLevelsIn {en : nbe.Engine} {ps : List U32} {F : U32 → Prop}
    (hF : ClosedClean (arenaCell en.t.scope.nodes) (NodeLevelsOK (fun l => (engineWorld en).LevelUsesOnly l ps)) F) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes (arenaCell en.t.scope.nodes) x raw → F x →
      TermLevelsIn (engineWorld en) ps x := by
  intro x raw hr
  induction hr with
  | bound hc => exact fun _ => .bound hc
  | free hc => exact fun _ => .free hc
  | natLit hc => exact fun _ => .natLit hc
  | strLit hc => exact fun _ => .strLit hc
  | sort hc =>
    intro hx
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .sort hc hcl
  | const hc =>
    intro hx
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .const hc hcl
  | app hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .app hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | lam hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .lam hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | pi hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .pi hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .letE hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
      (ih3 (hch _ (by simp [nodeChildren])))
  | proj hc _ ih =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .proj hc (ih (hch _ (by simp [nodeChildren])))

theorem TermLevelsIn.mono_world {W W' : Nbe.World} (hX : WorldExtends W W') {ps : List U32} {e : U32}
    (h : TermLevelsIn W ps e) : TermLevelsIn W' ps e := by
  induction h with
  | bound hc => exact .bound (hX.node _ _ hc)
  | free hc => exact .free (hX.node _ _ hc)
  | natLit hc => exact .natLit (hX.node _ _ hc)
  | strLit hc => exact .strLit (hX.node _ _ hc)
  | sort hc hl => exact .sort (hX.node _ _ hc) (hl.mono_world hX)
  | const hc hl => exact .const (hX.node _ _ hc) fun j hj => (hl j hj).mono_world hX
  | app hc _ _ ih1 ih2 => exact .app (hX.node _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hX.node _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hX.node _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hX.node _ _ hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj (hX.node _ _ hc) ih

/-- The universe-argument loop of `check_levels` returning the terms certifies every remaining argument
and returns the terms unchanged. -/
theorem check_levels_args_ok {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {v : alloc.vec.Vec (U32 × Option U32)} {v1 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v2 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known}
    {o : Option Bool} {b1 : Bool} {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission}
    {b3 : Bool} {i4 : U32} {v3 : alloc.vec.Vec nbe.reduction.Evaluation} {o1 : Option U32} {b4 : Bool}
    {o2 : Option inductive.Gadgets} {root : U32} {t3 : term.Terms}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {expr expr1 i5 : U32} {levels : expr_ast.universe_args.UniverseArgs}
    {s1 : scope_backend.Storage} {ls : Slice U32} :
    ∀ (i6 : Usize) (t4 : term.Terms),
      parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2 i b k o b1 i1 i2 i3 b2 a b3 i4 v3 o1 b4
        o2 root t3 seen todo expr expr1 i5 levels s1 ls i6 = Result.ok (Sum.inr t4) →
      t4 = t3 ∧ ∀ (j : Nat) (hj : j < ls.val.length), i6.val ≤ j →
        term.Universes.level_allowed t3.u ls.val[j] (alloc.vec.Vec.deref ck.en.params) = Result.ok true := by
  partial_induct parse.query.check_levels_loop0_loop0
  intro loop ih i6 t4 h
  beta_reduce at h
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨level, hlev, h⟩ := bind_eq_ok h
    obtain ⟨b5, hb5, h⟩ := bind_eq_ok h
    have hlv := slice_index_usize_eq hlev
    split at h
    · rename_i hb
      subst hb
      obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
      have hi8v : i8.val = i6.val + 1 := by
        have := UScalar.add_equiv i6 1#usize
        rw [hi8] at this
        exact this.2.1
      obtain ⟨rfl, hrest⟩ := ih i8 t4 h
      refine ⟨rfl, fun j hj hle => ?_⟩
      rcases Nat.eq_or_lt_of_le hle with heq | hgt
      · have hget : ls.val[j] = level := by
          subst heq
          rw [List.getElem?_eq_getElem hj] at hlv
          exact Option.some.inj hlv
        rw [hget]; exact hb5
      · exact hrest j hj (by omega)
    · obtain ⟨e, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
  · rename_i hge
    cases Result.ok_injective h
    refine ⟨rfl, fun j hj hle => ?_⟩
    have : ls.len.val = ls.val.length := Slice.len_val ls
    scalar_tac

/-- The walk's clean nodes: every `Sort` level and constant argument is allowed. -/
abbrev LevelsAllowed (u : term.Universes) (ps : Slice U32) : expr_ast.Node → Prop :=
  NodeLevelsOK (fun l => term.Universes.level_allowed u l ps = Result.ok true)

private theorem check_levels_loop_ok {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {v : alloc.vec.Vec (U32 × Option U32)} {v1 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v2 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known}
    {o : Option Bool} {b1 : Bool} {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission}
    {b3 : Bool} {i4 : U32} {v3 : alloc.vec.Vec nbe.reduction.Evaluation} {o1 : Option U32} {b4 : Bool}
    {o2 : Option inductive.Gadgets} {root : U32} :
    ∀ (todo : alloc.vec.Vec U32) (t3 : term.Terms)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      parse.query.check_levels_loop0 ck todo t s params v v1 t1 t2 v2 i b k o b1 i1 i2 i3 b2 a b3 i4 v3 o1 b4
        o2 root t3 seen = Result.ok r → r = .Ok () → InMemoryArenaWF t3.scope.nodes →
      WalkOK (arenaCell t3.scope.nodes) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (arenaCell t3.scope.nodes) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) F := by
  partial_induct parse.query.check_levels_loop0
  intro loop ih todo t3 seen r h hr hw hinv
  beta_reduce at h
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases vec_pop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, hsplit⟩
  · refine ⟨SetMem seen, fun _ h => h, by simp [hnil], fun x hx => ?_⟩
    obtain ⟨n, hn, hc, hch⟩ := hinv x hx
    exact ⟨n, hn, hc, fun c hc' => by simpa [hnil] using hch c hc'⟩
  dsimp only at h
  obtain ⟨⟨b5, seen1⟩, hins, h⟩ := bind_eq_ok h
  obtain ⟨hbt, hbf, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have he1 : SetMem seen1 e := (hmem e).mpr (.inl rfl)
  have finish : ∀ (todo2 : alloc.vec.Vec U32), loop todo2 t3 seen1 = Result.ok r →
      WalkOK (arenaCell t3.scope.nodes) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) seen1 todo2.val →
      (∀ x ∈ todo1.val, x ∈ todo2.val) →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (arenaCell t3.scope.nodes) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) F := by
    intro todo2 hl hw2 hsub
    obtain ⟨F, hF1, hF2, hF3⟩ := ih _ _ _ _ hl hr hw hw2
    refine ⟨F, fun x hx => hF1 x ((hmem x).mpr (.inr hx)), fun x hx => ?_, hF3⟩
    rw [hsplit] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hF2 x (hsub x hx)
    · simp only [List.mem_singleton] at hx
      subst hx
      exact hF1 _ he1
  have hold : ∀ (extra : List U32) x, SetMem seen x →
      ∃ n, arenaCell t3.scope.nodes x.val = some n ∧ LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params) n ∧
        ∀ c ∈ nodeChildren n, SetMem seen1 c ∨ c ∈ todo1.val ++ extra := by
    intro extra x hx
    obtain ⟨n, hn, hc, hch⟩ := hinv x hx
    refine ⟨n, hn, hc, fun c hc' => ?_⟩
    rcases hch c hc' with h1 | h1
    · exact .inl ((hmem c).mpr (.inr h1))
    · rw [hsplit] at h1
      rcases List.mem_append.mp h1 with h2 | h2
      · exact .inr (List.mem_append_left _ h2)
      · simp only [List.mem_singleton] at h2
        subst h2
        exact .inl he1
  split at h
  · rename_i hb
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    have hcell := arena_index_cell hw hn
    rw [cast_usize_val] at hcell
    have step : ∀ (todo2 : alloc.vec.Vec U32) (extra : List U32), loop todo2 t3 seen1 = Result.ok r →
        todo2.val = todo1.val ++ extra → LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params) n →
        (∀ c ∈ nodeChildren n, c ∈ extra) →
        ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
          ClosedClean (arenaCell t3.scope.nodes) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) F := by
      intro todo2 extra hl hv hcl hch
      refine finish todo2 hl (fun x hx => ?_) (fun x hx => by rw [hv]; exact List.mem_append_left _ hx)
      rw [hv]
      rcases (hmem x).mp hx with rfl | hx
      · exact ⟨n, hcell, hcl, fun c hc => .inr (List.mem_append_right _ (hch c hc))⟩
      · exact hold extra x hx
    obtain ⟨s2, hs2, h2⟩ := bind_eq_ok h
    clear h
    have h := h2
    clear h2
    cases n with
    | «Sort» l =>
      obtain ⟨b6, hb6, hs2⟩ := bind_eq_ok hs2
      cases b6
      · obtain ⟨e', -, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        simp only [bind_ok] at h
        rw [← Result.ok_injective h] at hr
        cases hr
      · cases Result.ok_injective hs2
        simp only [bind_ok] at h
        exact step todo1 ([] : List U32) h (by simp) hb6 (by simp [nodeChildren])
    | Const c us =>
      obtain ⟨ls, hls, hs2⟩ := bind_eq_ok hs2
      obtain ⟨s3, hl3, hs2⟩ := bind_eq_ok hs2
      cases s3 with
      | inl e' =>
        cases Result.ok_injective hs2
        simp only [bind_ok] at h
        rw [← Result.ok_injective h] at hr
        cases hr
      | inr t4 =>
        cases Result.ok_injective hs2
        simp only [bind_ok] at h
        obtain ⟨ht4, hall⟩ := check_levels_args_ok _ _ hl3
        rw [ht4] at h
        have hlsv := universe_args_slice hls
        refine step todo1 ([] : List U32) h (by simp) (fun j hj => ?_) (by simp [nodeChildren])
        rw [← hlsv] at hj
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
        exact hall m hm (Nat.zero_le _)
    | App x y =>
      cases Result.ok_injective hs2
      unwind h using [Layered.Nbe.vec_push]
      exact step _ ([x, y] : List U32) h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
    | Lam x y =>
      cases Result.ok_injective hs2
      unwind h using [Layered.Nbe.vec_push]
      exact step _ ([x, y] : List U32) h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
    | Pi x y =>
      cases Result.ok_injective hs2
      unwind h using [Layered.Nbe.vec_push]
      exact step _ ([x, y] : List U32) h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
    | Let x y z =>
      unwind hs2 using [Layered.Nbe.vec_push]
      cases Result.ok_injective hs2
      simp only [bind_ok] at h
      exact step _ ([x, y, z] : List U32) h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
    | Proj p q x =>
      unwind hs2 using [Layered.Nbe.vec_push]
      cases Result.ok_injective hs2
      simp only [bind_ok] at h
      exact step _ ([x] : List U32) h (by clear_steps; simp_all) trivial (by simp [nodeChildren])
    | Bound _ =>
      cases Result.ok_injective hs2
      simp only [bind_ok] at h
      exact step todo1 ([] : List U32) h (by simp) trivial (by simp [nodeChildren])
    | Free _ =>
      cases Result.ok_injective hs2
      simp only [bind_ok] at h
      exact step todo1 ([] : List U32) h (by simp) trivial (by simp [nodeChildren])
    | Nat _ =>
      cases Result.ok_injective hs2
      simp only [bind_ok] at h
      exact step todo1 ([] : List U32) h (by simp) trivial (by simp [nodeChildren])
    | Str _ =>
      cases Result.ok_injective hs2
      simp only [bind_ok] at h
      exact step todo1 ([] : List U32) h (by simp) trivial (by simp [nodeChildren])
  · rename_i hb
    have hin := hbf (by simpa using hb)
    refine finish todo1 h (fun x hx => ?_) (fun _ hx => hx)
    rcases (hmem x).mp hx with rfl | hx
    · simpa using hold [] x hin
    · simpa using hold [] x hx

/-- `parse::query::check_levels` (`parse/query.rs:90-132`): an accepted walk over a well-formed store
certifies that every level in the decoded `root` uses only the checker's parameters. -/
theorem check_levels_sound {ck : check.Checker} {root : U32}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hlw : LevelArenaWF ck.en.t.u.levels)
    (h : parse.query.check_levels ck root = Result.ok (.Ok ())) :
    TermLevelsIn (engineWorld ck.en) ck.en.params.val root := by
  unfold parse.query.check_levels at h
  obtain ⟨seen, hs, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  have hnone : ∀ k, ¬ SetMem seen k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hs
    unwind hs
    all_goals (cases Result.ok_injective hs; simp [SetMem, KernelModel.FiniteMap.empty])
  obtain ⟨F, -, hF2, hF3⟩ := check_levels_loop_ok _ _ _ _ h rfl hok.terms.nodesWF
    (fun x hx => absurd hx (hnone x))
  have hroot : F root := hF2 root (List.mem_singleton_self root)
  have hF : ClosedClean (arenaCell ck.en.t.scope.nodes)
      (NodeLevelsOK (fun l => (engineWorld ck.en).LevelUsesOnly l ck.en.params.val)) F := by
    intro x hx
    obtain ⟨n, hn, hcl, hch⟩ := hF3 x hx
    refine ⟨n, hn, ?_, hch⟩
    have hin := hok.terms.levelsIn _ _ hn
    cases n with
    | «Sort» l => exact level_allowed_usesOnly hlw hin hcl
    | Const c us => exact fun j hj => level_allowed_usesOnly hlw (hin j hj) (hcl j hj)
    | _ => trivial
  obtain ⟨n, hn, -⟩ := hF3 root hroot
  obtain ⟨raw, hraw⟩ := hok.terms.decodes root (arenaCell_some_lt hok.terms.nodesWF hn)
  exact closedClean_termLevelsIn hF hraw hroot

#print axioms check_levels_sound

end Layered.Check
